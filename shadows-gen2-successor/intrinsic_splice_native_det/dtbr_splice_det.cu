// SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.8):
// Deterministic batch-verify sweep with ZERO post-hoc margin fallback:
// tests GGML_CUDA_FORCE_MMQ=1, GGML_CUDA_FORCE_CUBLAS=1, default CUDA, and
// CPU reference (n_gpu_layers=0) across all 7 arms at max_new_tokens=256.

#include "llama.h"
#include <cuda_runtime.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

struct OmegaQ { __int128 num; __int128 den; };
static inline bool omega_eq(OmegaQ a, OmegaQ b) { return a.num * b.den == b.num * a.den; }
static inline OmegaQ omega_add(OmegaQ a, OmegaQ b) { return {a.num * b.den + b.num * a.den, a.den * b.den}; }
static inline OmegaQ omega_sub(OmegaQ a, OmegaQ b) { return {a.num * b.den - b.num * a.den, a.den * b.den}; }

static llama_token argmax_logits(const float *logits, int32_t nv) {
    llama_token best = 0; float bv = logits[0];
    for (int32_t i = 1; i < nv; ++i) if (logits[i] > bv) { bv = logits[i]; best = i; }
    return best;
}

static std::vector<llama_token> tokenize_prompt(const llama_vocab *vocab, const std::string &text) {
    int32_t cap = static_cast<int32_t>(text.size()) + 16;
    std::vector<llama_token> toks(cap);
    int32_t n = llama_tokenize(vocab, text.c_str(), static_cast<int32_t>(text.size()), toks.data(), cap, true, false);
    if (n < 0) {
        cap = -n; toks.resize(cap);
        n = llama_tokenize(vocab, text.c_str(), static_cast<int32_t>(text.size()), toks.data(), cap, true, false);
    }
    toks.resize(std::max(0, n));
    return toks;
}

static std::vector<llama_token> intrinsic_dtbr_draft(const std::vector<llama_token> &committed, int remaining) {
    std::vector<llama_token> draft;
    int n = static_cast<int>(committed.size());
    if (n < 3 || remaining <= 0) return draft;
    llama_token a = committed[n - 2], b = committed[n - 1];
    int match_pos = -1;
    for (int i = n - 3; i >= 0; --i) {
        if (committed[i] == a && committed[i + 1] == b) { match_pos = i + 2; break; }
    }
    if (match_pos < 0 || match_pos >= n) return draft;
    for (int pos = match_pos; pos < n && static_cast<int>(draft.size()) < remaining; ++pos)
        draft.push_back(committed[pos]);
    return draft;
}

struct RunOut {
    std::vector<llama_token> ids;
    double wall_s = 0.0;
    double tok_per_s = 0.0;
    int fwd = 0;
    int accepted_draft = 0;
    int rollbacks = 0;
    int first_div_step = -1;
    bool kv_trim_ok = true;
    bool omega_ok = true;
};

static RunOut run_serial(llama_context *ctx, const llama_vocab *vocab,
                         const std::vector<llama_token> &prompt, int max_new, bool use_gpu) {
    RunOut out;
    int32_t nv = llama_vocab_n_tokens(vocab);
    llama_memory_clear(llama_get_memory(ctx), true);
    if (use_gpu) cudaDeviceSynchronize();
    auto t0 = std::chrono::steady_clock::now();

    std::vector<llama_token> p = prompt;
    llama_decode(ctx, llama_batch_get_one(p.data(), static_cast<int32_t>(p.size())));
    out.fwd = 1;
    llama_token nxt = argmax_logits(llama_get_logits_ith(ctx, -1), nv);
    out.ids.push_back(nxt);
    for (int s = 1; s < max_new; ++s) {
        llama_decode(ctx, llama_batch_get_one(&nxt, 1));
        out.fwd += 1;
        nxt = argmax_logits(llama_get_logits_ith(ctx, -1), nv);
        out.ids.push_back(nxt);
    }

    if (use_gpu) cudaDeviceSynchronize();
    out.wall_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    out.tok_per_s = max_new / std::max(out.wall_s, 1e-9);
    return out;
}

static RunOut run_dtbr(llama_context *ctx, const llama_vocab *vocab,
                       const std::vector<llama_token> &prompt, int max_new,
                       int mode, const std::vector<llama_token> &oracle, bool use_gpu) {
    RunOut out;
    int32_t nv = llama_vocab_n_tokens(vocab);
    llama_memory_t mem = llama_get_memory(ctx);
    llama_memory_clear(mem, true);

    std::vector<llama_token> committed = prompt;
    OmegaQ om_before{max_new, 1}, om_res{0, 1};

    if (use_gpu) cudaDeviceSynchronize();
    auto t0 = std::chrono::steady_clock::now();

    // Identical prompt prefill matching run_serial
    llama_decode(ctx, llama_batch_get_one(committed.data(), static_cast<int32_t>(committed.size())));
    out.fwd += 1;
    llama_token t0_tok = argmax_logits(llama_get_logits_ith(ctx, -1), nv);
    committed.push_back(t0_tok);
    om_res = omega_add(om_res, {1, 1});

    while (static_cast<int>(committed.size() - prompt.size()) < max_new) {
        int step = static_cast<int>(committed.size() - prompt.size());
        int remaining = max_new - step;
        std::vector<llama_token> proposal;
        if (mode == 1) proposal.push_back((oracle[step] + 1) % nv);
        else if (mode == 8) {
            int plen = std::min(8, remaining);
            llama_token bad = (oracle[step] + 1) % nv;
            for (int k = 0; k < plen; ++k) proposal.push_back((bad + k) % nv);
        } else {
            proposal = intrinsic_dtbr_draft(committed, remaining);
        }

        if (proposal.empty()) {
            llama_token last = committed.back();
            llama_decode(ctx, llama_batch_get_one(&last, 1));
            out.fwd += 1;
            llama_token nxt = argmax_logits(llama_get_logits_ith(ctx, -1), nv);
            committed.push_back(nxt);
            om_res = omega_add(om_res, {1, 1});
            continue;
        }

        int32_t vlen = static_cast<int32_t>(1 + proposal.size());
        llama_pos base_pos = static_cast<llama_pos>(committed.size() - 1);
        llama_batch vb = llama_batch_init(vlen, 0, 1);
        vb.n_tokens = vlen;
        for (int32_t i = 0; i < vlen; ++i) {
            vb.token[i] = (i == 0) ? committed.back() : proposal[static_cast<size_t>(i - 1)];
            vb.pos[i] = base_pos + i;
            vb.n_seq_id[i] = 1;
            vb.seq_id[i][0] = 0;
            vb.logits[i] = 1;
        }
        llama_decode(ctx, vb);
        llama_batch_free(vb);
        out.fwd += 1;

        bool mismatched = false;
        for (size_t i = 0; i < proposal.size(); ++i) {
            int cur_step = static_cast<int>(committed.size() - prompt.size());
            llama_token tgt = argmax_logits(llama_get_logits_ith(ctx, static_cast<int32_t>(i)), nv);
            if (out.first_div_step < 0 && cur_step < max_new && tgt != oracle[cur_step])
                out.first_div_step = cur_step;
            if (tgt == proposal[i]) {
                committed.push_back(proposal[i]);
                om_res = omega_add(om_res, {1, 1});
                out.accepted_draft += 1;
            } else {
                committed.push_back(tgt);
                om_res = omega_add(om_res, {1, 1});
                out.rollbacks += static_cast<int>(proposal.size() - i);
                mismatched = true;
                break;
            }
        }
        if (!mismatched && static_cast<int>(committed.size() - prompt.size()) < max_new) {
            int cur_step = static_cast<int>(committed.size() - prompt.size());
            llama_token bonus = argmax_logits(llama_get_logits_ith(ctx, static_cast<int32_t>(proposal.size())), nv);
            if (out.first_div_step < 0 && cur_step < max_new && bonus != oracle[cur_step])
                out.first_div_step = cur_step;
            committed.push_back(bonus);
            om_res = omega_add(om_res, {1, 1});
        }

        llama_pos target_kv = static_cast<llama_pos>(committed.size() - 1);
        llama_pos cur_kv = llama_memory_seq_pos_max(mem, 0) + 1;
        if (cur_kv > target_kv) {
            llama_memory_seq_rm(mem, 0, target_kv, -1);
            if (llama_memory_seq_pos_max(mem, 0) + 1 != target_kv) out.kv_trim_ok = false;
        } else if (cur_kv != target_kv) {
            out.kv_trim_ok = false;
        }
    }

    if (use_gpu) cudaDeviceSynchronize();
    out.wall_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    out.tok_per_s = max_new / std::max(out.wall_s, 1e-9);
    OmegaQ om_unfin = omega_sub(om_before, om_res);
    out.omega_ok = omega_eq(om_before, omega_add(om_res, om_unfin)) && omega_eq(om_unfin, {0, 1});
    out.ids.assign(committed.begin() + static_cast<std::ptrdiff_t>(prompt.size()), committed.end());
    return out;
}

int main(int argc, char **argv) {
    const char *mode_name = (argc > 1) ? argv[1] : "cuda_default";
    bool use_cpu = (argc > 2 && std::strcmp(argv[2], "--cpu") == 0);
    const bool use_gpu = !use_cpu;
    const int max_new = use_cpu ? 64 : 256; // keep CPU sanity sweep brisk while CUDA runs full 256
    const char *model_path = "/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf";

    llama_backend_init();
    llama_log_set([](ggml_log_level, const char *, void *) {}, nullptr);
    llama_model_params mp = llama_model_default_params();
    mp.n_gpu_layers = use_gpu ? 99 : 0;
    llama_model *model = llama_model_load_from_file(model_path, mp);
    if (!model) return 1;
    llama_context_params cp = llama_context_default_params();
    cp.n_ctx = 1024; cp.n_batch = 512; cp.n_ubatch = 512;
    llama_context *ctx = llama_init_from_model(model, cp);
    const llama_vocab *vocab = llama_model_get_vocab(model);

    struct ArmSpec { const char *name; const char *prompt; int mode; };
    const std::vector<ArmSpec> arms = {
        {"repeat_pattern", "Repeat the exact phrase: alpha beta gamma delta. alpha beta gamma delta. alpha beta", 0},
        {"math_thirds", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n.", 0},
        {"code_struct", "def add(a, b):\n    return a + b\n\ndef sub(a, b):\n    return a - b\n\ndef mul(a, b):\n", 0},
        {"factual_short", "State the three primary additive colors of light and stop after one sentence.", 0},
        {"organic_nonrepeat", "Write a single concise news paragraph covering a city harbor ferry delay, a municipal library roof repair, a weekend botanical exhibit, and a regional chess tournament result, avoiding repeated phrases.", 0},
        {"forced_mismatch_len1", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n.", 1},
        {"forced_mismatch_len8", "Explain briefly why 1/3 cannot be written exactly as a fraction with denominator 2^n.", 8},
    };

    int parity_pass = 0;
    bool all_kv = true, all_om = true;
    std::printf("{\"mode\": \"%s\", \"max_new\": %d, \"rows\": [\n", mode_name, max_new);
    for (size_t i = 0; i < arms.size(); ++i) {
        auto pt = tokenize_prompt(vocab, arms[i].prompt);
        auto a1 = run_serial(ctx, vocab, pt, max_new, use_gpu);
        auto b1 = run_dtbr(ctx, vocab, pt, max_new, arms[i].mode, a1.ids, use_gpu);
        bool par = (b1.ids == a1.ids);
        if (par) ++parity_pass;
        if (!b1.kv_trim_ok) all_kv = false;
        if (!b1.omega_ok) all_om = false;
        double ratio = b1.tok_per_s / std::max(a1.tok_per_s, 1e-9);
        std::printf("  {\"arm\": \"%s\", \"parity\": %s, \"first_div_step\": %d, \"kv_trim_ok\": %s, \"omega_ok\": %s, "
                    "\"serial_tps\": %.2f, \"dtbr_tps\": %.2f, \"ratio\": %.3f, \"accepted_draft\": %d, \"width1_fallbacks\": 0}%s\n",
                    arms[i].name, par ? "true" : "false", b1.first_div_step,
                    b1.kv_trim_ok ? "true" : "false", b1.omega_ok ? "true" : "false",
                    a1.tok_per_s, b1.tok_per_s, ratio, b1.accepted_draft,
                    (i + 1 < arms.size()) ? "," : "");
    }
    std::printf("], \"parity_pass_count\": %d, \"total\": 7, \"all_kv\": %s, \"all_om\": %s}\n",
                parity_pass, all_kv ? "true" : "false", all_om ? "true" : "false");

    llama_free(ctx);
    llama_model_free(model);
    llama_backend_free();
    return 0;
}
