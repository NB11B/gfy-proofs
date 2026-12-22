// SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.6):
// Native C++/CUDA prototype of the intrinsic DTBR suffix-draft + KV-crop
// rollback loop against SmolLM2-135M-Instruct-Q4_K_M.gguf via libllama.so.
//
// Zero host K policy, zero Reflex fallback, exact __int128 Omega rational
// conservation (zero floats in gate accounting), explicit llama_memory_seq_rm
// KV rollback cropping, and CUDA-synchronized ABBA timing (A -> B -> B -> A).

#include "llama.h"
#include <cuda_runtime.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

struct OmegaQ {
    __int128 num;
    __int128 den;
};

static inline bool omega_eq(OmegaQ a, OmegaQ b) {
    return a.num * b.den == b.num * a.den;
}

static inline OmegaQ omega_add(OmegaQ a, OmegaQ b) {
    return {a.num * b.den + b.num * a.den, a.den * b.den};
}

static inline OmegaQ omega_sub(OmegaQ a, OmegaQ b) {
    return {a.num * b.den - b.num * a.den, a.den * b.den};
}

static std::vector<llama_token> tokenize_prompt(const llama_vocab *vocab, const std::string &text) {
    int32_t cap = static_cast<int32_t>(text.size()) + 16;
    std::vector<llama_token> toks(cap);
    int32_t n = llama_tokenize(vocab, text.c_str(), static_cast<int32_t>(text.size()),
                               toks.data(), cap, true, false);
    if (n < 0) {
        cap = -n;
        toks.resize(cap);
        n = llama_tokenize(vocab, text.c_str(), static_cast<int32_t>(text.size()),
                           toks.data(), cap, true, false);
    }
    toks.resize(std::max(0, n));
    return toks;
}

static llama_token argmax_logits(const float *logits, int32_t n_vocab) {
    llama_token best = 0;
    float best_v = logits[0];
    for (int32_t i = 1; i < n_vocab; ++i) {
        if (logits[i] > best_v) {
            best_v = logits[i];
            best = i;
        }
    }
    return best;
}

// Intrinsic context-owned continuation (NO host K policy, NO Reflex)
static std::vector<llama_token> intrinsic_dtbr_draft(const std::vector<llama_token> &committed, int remaining) {
    std::vector<llama_token> draft;
    int n = static_cast<int>(committed.size());
    if (n < 3 || remaining <= 0) return draft;
    llama_token a = committed[n - 2];
    llama_token b = committed[n - 1];
    int match_pos = -1;
    for (int i = n - 3; i >= 0; --i) {
        if (committed[i] == a && committed[i + 1] == b) {
            match_pos = i + 2;
            break;
        }
    }
    if (match_pos < 0 || match_pos >= n) return draft;
    for (int pos = match_pos; pos < n && static_cast<int>(draft.size()) < remaining; ++pos) {
        draft.push_back(committed[pos]);
    }
    return draft;
}

struct RunOut {
    std::vector<llama_token> token_ids;
    double wall_s = 0.0;
    double tok_per_s = 0.0;
    int forward_calls = 0;
    int accepted_draft_tokens = 0;
    int rollbacks = 0;
    int cropped_kv = 0;
    bool kv_trim_ok = true;
    bool omega_ok = true;
};

static RunOut run_serial(llama_context *ctx, const llama_vocab *vocab,
                         const std::vector<llama_token> &prompt, int max_new) {
    RunOut out;
    int32_t n_vocab = llama_vocab_n_tokens(vocab);
    llama_memory_t mem = llama_get_memory(ctx);
    llama_memory_clear(mem, true);

    cudaDeviceSynchronize();
    auto t0 = std::chrono::steady_clock::now();

    std::vector<llama_token> p = prompt;
    llama_batch b = llama_batch_get_one(p.data(), static_cast<int32_t>(p.size()));
    if (llama_decode(ctx, b) != 0) {
        std::fprintf(stderr, "serial prefill decode failed\n");
        std::exit(2);
    }
    out.forward_calls = 1;
    llama_token nxt = argmax_logits(llama_get_logits_ith(ctx, -1), n_vocab);
    out.token_ids.push_back(nxt);

    for (int s = 1; s < max_new; ++s) {
        llama_batch sb = llama_batch_get_one(&nxt, 1);
        if (llama_decode(ctx, sb) != 0) {
            std::fprintf(stderr, "serial step decode failed\n");
            std::exit(2);
        }
        out.forward_calls += 1;
        nxt = argmax_logits(llama_get_logits_ith(ctx, -1), n_vocab);
        out.token_ids.push_back(nxt);
    }

    cudaDeviceSynchronize();
    auto t1 = std::chrono::steady_clock::now();
    out.wall_s = std::chrono::duration<double>(t1 - t0).count();
    out.tok_per_s = max_new / std::max(out.wall_s, 1e-9);
    return out;
}

static RunOut run_dtbr(llama_context *ctx, const llama_vocab *vocab,
                       const std::vector<llama_token> &prompt, int max_new,
                       int mode, const std::vector<llama_token> &oracle) {
    // mode: 0 = intrinsic_dtbr, 1 = forced_mismatch_len1, 8 = forced_mismatch_len8
    RunOut out;
    int32_t n_vocab = llama_vocab_n_tokens(vocab);
    llama_memory_t mem = llama_get_memory(ctx);
    llama_memory_clear(mem, true);

    std::vector<llama_token> committed = prompt;
    OmegaQ omega_before{max_new, 1};
    OmegaQ omega_resolved{0, 1};

    cudaDeviceSynchronize();
    auto t0 = std::chrono::steady_clock::now();

    // Prefill prompt[:-1] so invariant holds: kv_len == len(committed) - 1
    if (committed.size() > 1) {
        llama_batch pre = llama_batch_get_one(committed.data(), static_cast<int32_t>(committed.size() - 1));
        if (llama_decode(ctx, pre) != 0) {
            std::fprintf(stderr, "dtbr prefill decode failed\n");
            std::exit(2);
        }
        out.forward_calls += 1;
    }

    while (static_cast<int>(committed.size() - prompt.size()) < max_new) {
        int step = static_cast<int>(committed.size() - prompt.size());
        int remaining = max_new - step;
        std::vector<llama_token> proposal;
        if (mode == 1) {
            proposal.push_back((oracle[step] + 1) % n_vocab);
        } else if (mode == 8) {
            int plen = std::min(8, remaining);
            llama_token bad = (oracle[step] + 1) % n_vocab;
            for (int k = 0; k < plen; ++k) proposal.push_back((bad + k) % n_vocab);
        } else {
            proposal = intrinsic_dtbr_draft(committed, remaining);
        }

        if (proposal.empty()) {
            llama_token last = committed.back();
            llama_batch sb = llama_batch_get_one(&last, 1);
            if (llama_decode(ctx, sb) != 0) {
                std::fprintf(stderr, "dtbr width-1 decode failed\n");
                std::exit(2);
            }
            out.forward_calls += 1;
            llama_token nxt = argmax_logits(llama_get_logits_ith(ctx, -1), n_vocab);
            committed.push_back(nxt);
            omega_resolved = omega_add(omega_resolved, {1, 1});
            continue;
        }

        // Use llama_batch_init so logits are computed for EVERY position in the verify batch
        int32_t vlen = static_cast<int32_t>(1 + proposal.size());
        llama_batch vb = llama_batch_init(vlen, 0, 1);
        llama_pos base_pos = static_cast<llama_pos>(committed.size() - 1);
        vb.n_tokens = vlen;
        for (int32_t i = 0; i < vlen; ++i) {
            vb.token[i] = (i == 0) ? committed.back() : proposal[static_cast<size_t>(i - 1)];
            vb.pos[i] = base_pos + i;
            vb.n_seq_id[i] = 1;
            vb.seq_id[i][0] = 0;
            vb.logits[i] = 1;
        }
        int dec_rc = llama_decode(ctx, vb);
        llama_batch_free(vb);
        if (dec_rc != 0) {
            std::fprintf(stderr, "dtbr verify decode failed (%d)\n", dec_rc);
            std::exit(2);
        }
        out.forward_calls += 1;

        bool mismatched = false;
        for (size_t i = 0; i < proposal.size(); ++i) {
            const float *lg = llama_get_logits_ith(ctx, static_cast<int32_t>(i));
            if (!lg) {
                std::fprintf(stderr, "null logits at %zu\n", i);
                std::exit(3);
            }
            llama_token tgt = argmax_logits(lg, n_vocab);
            if (tgt == proposal[i]) {
                committed.push_back(proposal[i]);
                omega_resolved = omega_add(omega_resolved, {1, 1});
                out.accepted_draft_tokens += 1;
            } else {
                committed.push_back(tgt);
                omega_resolved = omega_add(omega_resolved, {1, 1});
                out.rollbacks += static_cast<int>(proposal.size() - i);
                mismatched = true;
                break;
            }
        }
        if (!mismatched && static_cast<int>(committed.size() - prompt.size()) < max_new) {
            const float *lg = llama_get_logits_ith(ctx, static_cast<int32_t>(proposal.size()));
            if (!lg) {
                std::fprintf(stderr, "null bonus logits\n");
                std::exit(3);
            }
            llama_token bonus = argmax_logits(lg, n_vocab);
            committed.push_back(bonus);
            omega_resolved = omega_add(omega_resolved, {1, 1});
        }

        // Explicit KV-cache rollback crop: kv_len == len(committed) - 1
        llama_pos target_kv = static_cast<llama_pos>(committed.size() - 1);
        llama_pos cur_kv = llama_memory_seq_pos_max(mem, 0) + 1;
        if (cur_kv > target_kv) {
            int delta = static_cast<int>(cur_kv - target_kv);
            llama_memory_seq_rm(mem, 0, target_kv, -1);
            out.cropped_kv += delta;
            llama_pos after_kv = llama_memory_seq_pos_max(mem, 0) + 1;
            if (after_kv != target_kv) out.kv_trim_ok = false;
        } else if (cur_kv != target_kv) {
            out.kv_trim_ok = false;
        }
    }

    cudaDeviceSynchronize();
    auto t1 = std::chrono::steady_clock::now();
    out.wall_s = std::chrono::duration<double>(t1 - t0).count();
    out.tok_per_s = max_new / std::max(out.wall_s, 1e-9);

    OmegaQ omega_unfinished = omega_sub(omega_before, omega_resolved);
    out.omega_ok = omega_eq(omega_before, omega_add(omega_resolved, omega_unfinished)) &&
                   omega_eq(omega_unfinished, {0, 1});

    out.token_ids.assign(committed.begin() + static_cast<std::ptrdiff_t>(prompt.size()), committed.end());
    return out;
}

static double median2(double a, double b) {
    return 0.5 * (a + b);
}

int main() {
    const char *model_path = "/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf";
    const int max_new = 256;

    llama_backend_init();
    llama_log_set([](ggml_log_level, const char *, void *) {}, nullptr);

    llama_model_params mparams = llama_model_default_params();
    mparams.n_gpu_layers = 99;
    llama_model *model = llama_model_load_from_file(model_path, mparams);
    if (!model) {
        std::fprintf(stderr, "Failed to load model %s\n", model_path);
        return 1;
    }

    llama_context_params cparams = llama_context_default_params();
    cparams.n_ctx = 1024;
    cparams.n_batch = 512;
    cparams.n_ubatch = 512;
    llama_context *ctx = llama_init_from_model(model, cparams);
    if (!ctx) {
        std::fprintf(stderr, "Failed to init context\n");
        llama_model_free(model);
        return 1;
    }
    const llama_vocab *vocab = llama_model_get_vocab(model);

    struct ArmSpec {
        const char *name;
        const char *prompt;
        int mode; // 0=intrinsic, 1=forced1, 8=forced8
    };
    const std::vector<ArmSpec> arms = {
        {"repeat_pattern", "Repeat the exact phrase: alpha beta gamma delta. alpha beta gamma delta. alpha beta", 0},
        {"math_thirds", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n.", 0},
        {"code_struct", "def add(a, b):\n    return a + b\n\ndef sub(a, b):\n    return a - b\n\ndef mul(a, b):\n", 0},
        {"factual_short", "State the three primary additive colors of light and stop after one sentence.", 0},
        {"organic_nonrepeat", "Write a single concise news paragraph covering a city harbor ferry delay, a municipal library roof repair, a weekend botanical exhibit, and a regional chess tournament result, avoiding repeated phrases.", 0},
        {"forced_mismatch_len1", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n.", 1},
        {"forced_mismatch_len8", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n.", 8},
    };

    // Warmup
    {
        auto wp = tokenize_prompt(vocab, "Warmup.");
        auto wo = run_serial(ctx, vocab, wp, 16);
        (void)run_dtbr(ctx, vocab, wp, 16, 0, wo.token_ids);
    }

    bool all_ok = true;
    std::printf("{\n  \"ticket\": \"SHADOWS-INTRINSIC-SPLICE-001-WP8.6\",\n");
    std::printf("  \"model_gguf\": \"%s\",\n", model_path);
    std::printf("  \"max_new_tokens\": %d,\n", max_new);
    std::printf("  \"pairing\": \"ABBA\",\n");
    std::printf("  \"llamacpp_wp85_ref\": {\"serial_raw_med_tps\": 637.40, \"ngram_mod_repeat_tps\": 1132.70},\n");
    std::printf("  \"rows\": [\n");

    for (size_t idx = 0; idx < arms.size(); ++idx) {
        const auto &arm = arms[idx];
        auto pt = tokenize_prompt(vocab, arm.prompt);
        auto oracle_run = run_serial(ctx, vocab, pt, max_new);

        // ABBA: A -> B -> B -> A
        auto a1 = run_serial(ctx, vocab, pt, max_new);
        auto b1 = run_dtbr(ctx, vocab, pt, max_new, arm.mode, oracle_run.token_ids);
        auto b2 = run_dtbr(ctx, vocab, pt, max_new, arm.mode, oracle_run.token_ids);
        auto a2 = run_serial(ctx, vocab, pt, max_new);

        bool parity = (a1.token_ids == oracle_run.token_ids) &&
                      (a2.token_ids == oracle_run.token_ids) &&
                      (b1.token_ids == oracle_run.token_ids) &&
                      (b2.token_ids == oracle_run.token_ids);
        bool kv_ok = b1.kv_trim_ok && b2.kv_trim_ok;
        bool om_ok = b1.omega_ok && b2.omega_ok;
        bool zero_ok = (arm.mode == 0) || (b1.accepted_draft_tokens == 0 && b2.accepted_draft_tokens == 0);
        if (!(parity && kv_ok && om_ok && zero_ok)) all_ok = false;

        double ser_med = median2(a1.tok_per_s, a2.tok_per_s);
        double dtbr_med = median2(b1.tok_per_s, b2.tok_per_s);
        double ratio = dtbr_med / std::max(ser_med, 1e-9);

        std::printf("    {\"arm\": \"%s\", \"parity\": %s, \"kv_trim_ok\": %s, \"omega_ok\": %s, "
                    "\"serial_tps\": %.2f, \"dtbr_tps\": %.2f, \"ratio\": %.3f, "
                    "\"fwd_dtbr\": %d, \"fwd_serial\": %d, \"accepted_draft\": %d, "
                    "\"rollbacks\": %d, \"cropped_kv\": %d}%s\n",
                    arm.name,
                    parity ? "true" : "false",
                    kv_ok ? "true" : "false",
                    om_ok ? "true" : "false",
                    ser_med, dtbr_med, ratio,
                    b1.forward_calls, a1.forward_calls,
                    b1.accepted_draft_tokens, b1.rollbacks, b1.cropped_kv,
                    (idx + 1 < arms.size()) ? "," : "");
    }

    std::printf("  ],\n  \"all_ok\": %s\n}\n", all_ok ? "true" : "false");

    llama_free(ctx);
    llama_model_free(model);
    llama_backend_free();
    return all_ok ? 0 : 1;
}
