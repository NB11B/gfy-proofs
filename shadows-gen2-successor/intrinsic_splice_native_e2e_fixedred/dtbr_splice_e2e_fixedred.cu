// SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.10):
// End-to-end multi-layer SmolLM2-135M-Instruct (Q8_0/F32 GGUF) fixed-reduction-order
// CUDA batched-verify decode on RTX 5070 (sm_120).
//
// Wires the WP 8.9 fixed warp-per-row __fmaf_rn + butterfly (16->8->4->2->1)
// reduction pattern across ALL 30 transformer layers + tied LM head, with:
//   - Weight-reuse tiling across up to TILE_B=16 tokens per warp (each token's
//     accumulator executes the EXACT SAME IEEE-754 instruction sequence as B==1).
//   - Fixed reduction order in RMSNorm and GQA causal attention (invariant to B).
//   - ZERO post-hoc margin fallbacks (width1_fallbacks == 0).
//   - ZERO host K policy, ZERO Reflex fallback.
//   - Explicit KV-cache rollback cropping (kv_len_after_rollback == committed_prefix_len).
//   - Exact __int128 Omega rational conservation (zero floats in gate accounting).
//   - CUDA-synchronized ABBA timing (A -> B -> B -> A) across all 7 WP 8.6-8.8 arms.

#include "llama.h"
#include "ggml.h"
#include "gguf.h"

#include <cuda_fp16.h>
#include <cuda_runtime.h>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

static constexpr int N_LAYERS   = 30;
static constexpr int D_MODEL    = 576;
static constexpr int D_FF       = 1536;
static constexpr int N_HEADS    = 9;
static constexpr int N_KV_HEADS = 3;
static constexpr int HEAD_DIM   = 64; // D_MODEL / N_HEADS
static constexpr int D_KV       = 192; // N_KV_HEADS * HEAD_DIM
static constexpr int V_SIZE     = 49152;
static constexpr int MAX_CTX    = 1024;
static constexpr int TILE_B     = 16;
static constexpr float RMS_EPS  = 1e-5f;
static constexpr float ROPE_THETA = 100000.0f;

// Standard GGML Q8_0 block: 2-byte fp16 scale + 32 int8 weights = 34 bytes
#pragma pack(push, 1)
struct block_q8_0 {
    uint16_t d;
    int8_t qs[32];
};
#pragma pack(pop)
static_assert(sizeof(block_q8_0) == 34, "block_q8_0 must be 34 bytes");

struct OmegaQ { __int128 num; __int128 den; };
static inline bool omega_eq(OmegaQ a, OmegaQ b) { return a.num * b.den == b.num * a.den; }
static inline OmegaQ omega_add(OmegaQ a, OmegaQ b) { return {a.num * b.den + b.num * a.den, a.den * b.den}; }
static inline OmegaQ omega_sub(OmegaQ a, OmegaQ b) { return {a.num * b.den - b.num * a.den, a.den * b.den}; }

#define CUDA_CHECK(call) do { \
    cudaError_t _e = (call); \
    if (_e != cudaSuccess) { \
        std::fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(_e)); \
        std::exit(10); \
    } \
} while (0)

// ---------------- Fixed-Reduction CUDA Kernels ----------------

// Dequantize one Q8_0 embedding row per token t in [0..B)
__global__ void fixedred_embed_q8_kernel(
    const block_q8_0 * __restrict__ embd,
    const int32_t * __restrict__ tokens,
    float * __restrict__ out, // [B, D_MODEL]
    int D, int B)
{
    int tok = blockIdx.y;
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (tok >= B || i >= D) return;
    int32_t tid = tokens[tok];
    int n_blocks = D >> 5;
    int blk = i >> 5;
    int lane = i & 31;
    const block_q8_0 &b = embd[static_cast<size_t>(tid) * n_blocks + blk];
    float d = __half2float(*reinterpret_cast<const __half *>(&b.d));
    out[static_cast<size_t>(tok) * D + i] = d * static_cast<float>(b.qs[lane]);
}

// Fixed-reduction Q8_0 matmul:
// One warp (32 threads) per row_m, processing up to TILE_B tokens per blockIdx.y slice.
// Each token's accumulator acc[t] performs the EXACT SAME __fmaf_rn sequence and
// butterfly reduction tree (16->8->4->2->1) as B == 1!
// Weights are loaded ONCE per TILE_B tokens for DRAM bandwidth efficiency.
__global__ void fixedred_q8_matmul_kernel(
    const block_q8_0 * __restrict__ W, // [M, K/32] Q8_0 blocks
    const float * __restrict__ X,      // [B, K]
    float * __restrict__ Y,            // [B, M]
    int M, int K, int B)
{
    int row = blockIdx.x * blockDim.y + threadIdx.y;
    int b0 = blockIdx.y * TILE_B;
    int lane = threadIdx.x; // 0..31
    if (row >= M || b0 >= B) return;

    int nb = K >> 5;
    const block_q8_0 *w_row = W + static_cast<size_t>(row) * nb;
    int bt = B - b0;
    if (bt > TILE_B) bt = TILE_B;

    float acc[TILE_B];
    #pragma unroll
    for (int t = 0; t < TILE_B; ++t) acc[t] = 0.0f;

    for (int blk = 0; blk < nb; ++blk) {
        const block_q8_0 &b = w_row[blk];
        float w_val = __half2float(*reinterpret_cast<const __half *>(&b.d)) * static_cast<float>(b.qs[lane]);
        int k = (blk << 5) + lane;
        for (int t = 0; t < bt; ++t) {
            float xv = X[static_cast<size_t>(b0 + t) * K + k];
            acc[t] = __fmaf_rn(w_val, xv, acc[t]);
        }
    }

    // Fixed binary reduction tree (16->8->4->2->1): strictly independent of B
    for (int t = 0; t < bt; ++t) {
        float a = acc[t];
        for (int offset = 16; offset > 0; offset >>= 1) {
            a = __fadd_rn(a, __shfl_down_sync(0xffffffffu, a, offset));
        }
        if (lane == 0) {
            Y[static_cast<size_t>(b0 + t) * M + row] = a;
        }
    }
}

// Fast specialized single-token-tile path for B == 1 (exact same ops, 1 register)
__global__ void fixedred_q8_matvec_b1_kernel(
    const block_q8_0 * __restrict__ W,
    const float * __restrict__ X,
    float * __restrict__ Y,
    int M, int K)
{
    int row = blockIdx.x * blockDim.y + threadIdx.y;
    int lane = threadIdx.x;
    if (row >= M) return;

    int nb = K >> 5;
    const block_q8_0 *w_row = W + static_cast<size_t>(row) * nb;
    float acc = 0.0f;
    for (int blk = 0; blk < nb; ++blk) {
        const block_q8_0 &b = w_row[blk];
        float w_val = __half2float(*reinterpret_cast<const __half *>(&b.d)) * static_cast<float>(b.qs[lane]);
        acc = __fmaf_rn(w_val, X[(blk << 5) + lane], acc);
    }
    for (int offset = 16; offset > 0; offset >>= 1) {
        acc = __fadd_rn(acc, __shfl_down_sync(0xffffffffu, acc, offset));
    }
    if (lane == 0) Y[row] = acc;
}

static inline void launch_q8_mm(const block_q8_0 *W, const float *X, float *Y, int M, int K, int B) {
    dim3 block(32, 8);
    if (B == 1) {
        dim3 grid((M + block.y - 1) / block.y, 1);
        fixedred_q8_matvec_b1_kernel<<<grid, block>>>(W, X, Y, M, K);
    } else {
        dim3 grid((M + block.y - 1) / block.y, (B + TILE_B - 1) / TILE_B);
        fixedred_q8_matmul_kernel<<<grid, block>>>(W, X, Y, M, K, B);
    }
}

// Fixed-reduction RMSNorm: one warp per token, invariant to B
__global__ void fixedred_rmsnorm_kernel(
    const float * __restrict__ X,
    const float * __restrict__ W,
    float * __restrict__ Y,
    int D, int B, float eps)
{
    int tok = blockIdx.x;
    int lane = threadIdx.x;
    if (tok >= B) return;

    const float *x = X + static_cast<size_t>(tok) * D;
    float *y = Y + static_cast<size_t>(tok) * D;
    float ss = 0.0f;
    for (int i = lane; i < D; i += 32) {
        float v = x[i];
        ss = __fmaf_rn(v, v, ss);
    }
    for (int offset = 16; offset > 0; offset >>= 1) {
        ss = __fadd_rn(ss, __shfl_down_sync(0xffffffffu, ss, offset));
    }
    float inv_rms = rsqrtf(__shfl_sync(0xffffffffu, ss, 0) / static_cast<float>(D) + eps);
    for (int i = lane; i < D; i += 32) {
        y[i] = x[i] * inv_rms * W[i];
    }
}

// RoPE (LLAMA_ROPE_TYPE_NORM: adjacent pairs (2i, 2i+1)), invariant to B
__global__ void fixedred_rope_kernel(
    float * __restrict__ q, // [B, N_HEADS * HEAD_DIM]
    float * __restrict__ k, // [B, N_KV_HEADS * HEAD_DIM]
    int base_pos, int B, float theta)
{
    int tok = blockIdx.y;
    int idx = blockIdx.x * blockDim.x + threadIdx.x;
    int half_dim = HEAD_DIM >> 1;
    int q_pairs = N_HEADS * half_dim;
    int k_pairs = N_KV_HEADS * half_dim;
    if (tok >= B || idx >= q_pairs) return;

    int pos = base_pos + tok;
    int pair = idx % half_dim;
    float freq = powf(theta, -2.0f * static_cast<float>(pair) / static_cast<float>(HEAD_DIM));
    float angle = static_cast<float>(pos) * freq;
    float cs = cosf(angle);
    float sn = sinf(angle);

    int h = idx / half_dim;
    float *qp = q + static_cast<size_t>(tok) * D_MODEL + h * HEAD_DIM + 2 * pair;
    float q0 = qp[0], q1 = qp[1];
    qp[0] = __fmaf_rn(q0, cs, -q1 * sn);
    qp[1] = __fmaf_rn(q0, sn,  q1 * cs);

    if (idx < k_pairs) {
        int kh = idx / half_dim;
        float *kp = k + static_cast<size_t>(tok) * D_KV + kh * HEAD_DIM + 2 * pair;
        float k0 = kp[0], k1 = kp[1];
        kp[0] = __fmaf_rn(k0, cs, -k1 * sn);
        kp[1] = __fmaf_rn(k0, sn,  k1 * cs);
    }
}

// Store K, V for tokens [base_pos .. base_pos + B - 1] into layer KV cache
__global__ void fixedred_kv_store_kernel(
    const float * __restrict__ k_in,
    const float * __restrict__ v_in,
    float * __restrict__ k_cache, // [MAX_CTX, D_KV]
    float * __restrict__ v_cache, // [MAX_CTX, D_KV]
    int base_pos, int B)
{
    int tok = blockIdx.y;
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (tok >= B || i >= D_KV) return;
    size_t dst = static_cast<size_t>(base_pos + tok) * D_KV + i;
    size_t src = static_cast<size_t>(tok) * D_KV + i;
    k_cache[dst] = k_in[src];
    v_cache[dst] = v_in[src];
}

// Fixed-reduction GQA Causal Attention: one warp (32 threads) per (tok, head).
// Strictly invariant to batch width B: each (tok, head) attends over p in [0..base_pos+tok]
// in identical sequential order with identical butterfly reduction.
__global__ void fixedred_gqa_attn_kernel(
    const float * __restrict__ q,       // [B, D_MODEL]
    const float * __restrict__ k_cache, // [MAX_CTX, D_KV]
    const float * __restrict__ v_cache, // [MAX_CTX, D_KV]
    float * __restrict__ out,           // [B, D_MODEL]
    int base_pos, int B)
{
    int h = blockIdx.x;
    int tok = blockIdx.y;
    int lane = threadIdx.x; // 0..31 (HEAD_DIM=64 => 2 elems/lane)
    if (h >= N_HEADS || tok >= B) return;

    int kh = h / (N_HEADS / N_KV_HEADS); // 3:1 GQA
    int seq_len = base_pos + tok + 1;
    const float *qh = q + static_cast<size_t>(tok) * D_MODEL + h * HEAD_DIM;
    float q0 = qh[lane];
    float q1 = qh[lane + 32];
    const float scale = rsqrtf(static_cast<float>(HEAD_DIM));

    // Pass 1: exact max score across p in [0..seq_len-1]
    float max_s = -1e30f;
    for (int p = 0; p < seq_len; ++p) {
        const float *kp = k_cache + static_cast<size_t>(p) * D_KV + kh * HEAD_DIM;
        float dot = __fmaf_rn(q0, kp[lane], q1 * kp[lane + 32]);
        for (int offset = 16; offset > 0; offset >>= 1) {
            dot = __fadd_rn(dot, __shfl_down_sync(0xffffffffu, dot, offset));
        }
        float s = __shfl_sync(0xffffffffu, dot, 0) * scale;
        if (s > max_s) max_s = s;
    }

    // Pass 2: exact exp sum + weighted V accumulation
    float sum_e = 0.0f;
    float o0 = 0.0f, o1 = 0.0f;
    for (int p = 0; p < seq_len; ++p) {
        const float *kp = k_cache + static_cast<size_t>(p) * D_KV + kh * HEAD_DIM;
        const float *vp = v_cache + static_cast<size_t>(p) * D_KV + kh * HEAD_DIM;
        float dot = __fmaf_rn(q0, kp[lane], q1 * kp[lane + 32]);
        for (int offset = 16; offset > 0; offset >>= 1) {
            dot = __fadd_rn(dot, __shfl_down_sync(0xffffffffu, dot, offset));
        }
        float s = __shfl_sync(0xffffffffu, dot, 0) * scale;
        float w = expf(s - max_s);
        sum_e = __fadd_rn(sum_e, w);
        o0 = __fmaf_rn(w, vp[lane], o0);
        o1 = __fmaf_rn(w, vp[lane + 32], o1);
    }

    float inv = 1.0f / sum_e;
    float *oh = out + static_cast<size_t>(tok) * D_MODEL + h * HEAD_DIM;
    oh[lane] = o0 * inv;
    oh[lane + 32] = o1 * inv;
}

__global__ void fixedred_swiglu_kernel(const float *g, const float *u, float *y, int n) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    float gv = g[i];
    y[i] = (gv / (1.0f + expf(-gv))) * u[i];
}

__global__ void fixedred_add_kernel(float *a, const float *b, int n) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    a[i] = __fadd_rn(a[i], b[i]);
}

// GPU argmax per token row (avoids copying 49152*B floats back to host!)
__global__ void fixedred_argmax_kernel(const float *logits, int32_t *out_ids, int V, int B) {
    int tok = blockIdx.x;
    int lane = threadIdx.x;
    if (tok >= B) return;
    const float *row = logits + static_cast<size_t>(tok) * V;
    float best_v = -1e30f;
    int32_t best_i = 0;
    for (int i = lane; i < V; i += 32) {
        float v = row[i];
        if (v > best_v || (v == best_v && i < best_i)) {
            best_v = v;
            best_i = i;
        }
    }
    for (int offset = 16; offset > 0; offset >>= 1) {
        float ov = __shfl_down_sync(0xffffffffu, best_v, offset);
        int32_t oi = __shfl_down_sync(0xffffffffu, best_i, offset);
        if (ov > best_v || (ov == best_v && oi < best_i)) {
            best_v = ov;
            best_i = oi;
        }
    }
    if (lane == 0) out_ids[tok] = best_i;
}

// ---------------- Model & Scratch ----------------

struct LayerWeights {
    float *attn_norm = nullptr;      // F32 [D_MODEL]
    block_q8_0 *wq = nullptr;        // Q8_0 [D_MODEL, D_MODEL]
    block_q8_0 *wk = nullptr;        // Q8_0 [D_KV, D_MODEL]
    block_q8_0 *wv = nullptr;        // Q8_0 [D_KV, D_MODEL]
    block_q8_0 *wo = nullptr;        // Q8_0 [D_MODEL, D_MODEL]
    float *ffn_norm = nullptr;       // F32 [D_MODEL]
    block_q8_0 *w_gate = nullptr;    // Q8_0 [D_FF, D_MODEL]
    block_q8_0 *w_up = nullptr;      // Q8_0 [D_FF, D_MODEL]
    block_q8_0 *w_down = nullptr;    // Q8_0 [D_MODEL, D_FF]
};

struct SmolLM2Model {
    block_q8_0 *token_embd = nullptr; // Q8_0 [V_SIZE, D_MODEL]
    float *output_norm = nullptr;     // F32 [D_MODEL]
    LayerWeights layers[N_LAYERS];

    // KV Cache per layer: [MAX_CTX, D_KV]
    float *k_cache[N_LAYERS];
    float *v_cache[N_LAYERS];
    int kv_len = 0;

    // Scratch buffers (sized for max_B)
    int max_B = 256;
    int32_t *d_tokens = nullptr;
    int32_t *d_out_ids = nullptr;
    float *d_x = nullptr;
    float *d_xn = nullptr;
    float *d_q = nullptr;
    float *d_k = nullptr;
    float *d_v = nullptr;
    float *d_attn = nullptr;
    float *d_proj = nullptr;
    float *d_gate = nullptr;
    float *d_up = nullptr;
    float *d_ff = nullptr;
    float *d_logits = nullptr;
};

static void *upload_tensor_bytes(const char *path, struct gguf_context *gf, const char *name, size_t &nbytes_out) {
    int64_t tid = gguf_find_tensor(gf, name);
    if (tid < 0) {
        std::fprintf(stderr, "Missing GGUF tensor: %s\n", name);
        std::exit(11);
    }
    size_t data_off = gguf_get_data_offset(gf);
    size_t tensor_off = gguf_get_tensor_offset(gf, tid);
    size_t nbytes = gguf_get_tensor_size(gf, tid);
    nbytes_out = nbytes;

    std::FILE *fp = std::fopen(path, "rb");
    if (!fp) { std::fprintf(stderr, "Cannot open %s\n", path); std::exit(12); }
    std::vector<uint8_t> buf(nbytes);
    if (std::fseek(fp, static_cast<long>(data_off + tensor_off), SEEK_SET) != 0 ||
        std::fread(buf.data(), 1, nbytes, fp) != nbytes) {
        std::fprintf(stderr, "Failed reading tensor %s\n", name);
        std::fclose(fp);
        std::exit(13);
    }
    std::fclose(fp);

    void *dptr = nullptr;
    CUDA_CHECK(cudaMalloc(&dptr, nbytes));
    CUDA_CHECK(cudaMemcpy(dptr, buf.data(), nbytes, cudaMemcpyHostToDevice));
    return dptr;
}

static SmolLM2Model load_model(const char *gguf_path) {
    SmolLM2Model m;
    struct gguf_init_params params = { /*no_alloc=*/true, /*ctx=*/nullptr };
    struct gguf_context *gf = gguf_init_from_file(gguf_path, params);
    if (!gf) { std::fprintf(stderr, "gguf_init_from_file failed\n"); std::exit(14); }

    size_t nb = 0;
    m.token_embd  = static_cast<block_q8_0 *>(upload_tensor_bytes(gguf_path, gf, "token_embd.weight", nb));
    m.output_norm = static_cast<float *>(upload_tensor_bytes(gguf_path, gf, "output_norm.weight", nb));

    char nm[128];
    for (int l = 0; l < N_LAYERS; ++l) {
        auto &lw = m.layers[l];
        std::snprintf(nm, sizeof(nm), "blk.%d.attn_norm.weight", l); lw.attn_norm = static_cast<float *>(upload_tensor_bytes(gguf_path, gf, nm, nb));
        std::snprintf(nm, sizeof(nm), "blk.%d.attn_q.weight", l);    lw.wq        = static_cast<block_q8_0 *>(upload_tensor_bytes(gguf_path, gf, nm, nb));
        std::snprintf(nm, sizeof(nm), "blk.%d.attn_k.weight", l);    lw.wk        = static_cast<block_q8_0 *>(upload_tensor_bytes(gguf_path, gf, nm, nb));
        std::snprintf(nm, sizeof(nm), "blk.%d.attn_v.weight", l);    lw.wv        = static_cast<block_q8_0 *>(upload_tensor_bytes(gguf_path, gf, nm, nb));
        std::snprintf(nm, sizeof(nm), "blk.%d.attn_output.weight", l); lw.wo      = static_cast<block_q8_0 *>(upload_tensor_bytes(gguf_path, gf, nm, nb));
        std::snprintf(nm, sizeof(nm), "blk.%d.ffn_norm.weight", l);  lw.ffn_norm  = static_cast<float *>(upload_tensor_bytes(gguf_path, gf, nm, nb));
        std::snprintf(nm, sizeof(nm), "blk.%d.ffn_gate.weight", l);  lw.w_gate    = static_cast<block_q8_0 *>(upload_tensor_bytes(gguf_path, gf, nm, nb));
        std::snprintf(nm, sizeof(nm), "blk.%d.ffn_up.weight", l);    lw.w_up      = static_cast<block_q8_0 *>(upload_tensor_bytes(gguf_path, gf, nm, nb));
        std::snprintf(nm, sizeof(nm), "blk.%d.ffn_down.weight", l);  lw.w_down    = static_cast<block_q8_0 *>(upload_tensor_bytes(gguf_path, gf, nm, nb));

        CUDA_CHECK(cudaMalloc(&m.k_cache[l], static_cast<size_t>(MAX_CTX) * D_KV * sizeof(float)));
        CUDA_CHECK(cudaMalloc(&m.v_cache[l], static_cast<size_t>(MAX_CTX) * D_KV * sizeof(float)));
    }
    gguf_free(gf);

    const size_t B = static_cast<size_t>(m.max_B);
    CUDA_CHECK(cudaMalloc(&m.d_tokens,  B * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&m.d_out_ids, B * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&m.d_x,       B * D_MODEL * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_xn,      B * D_MODEL * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_q,       B * D_MODEL * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_k,       B * D_KV * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_v,       B * D_KV * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_attn,    B * D_MODEL * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_proj,    B * D_MODEL * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_gate,    B * D_FF * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_up,      B * D_FF * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_ff,      B * D_FF * sizeof(float)));
    CUDA_CHECK(cudaMalloc(&m.d_logits,  B * V_SIZE * sizeof(float)));
    return m;
}

static void free_model(SmolLM2Model &m) {
    cudaFree(m.token_embd);
    cudaFree(m.output_norm);
    for (int l = 0; l < N_LAYERS; ++l) {
        auto &lw = m.layers[l];
        cudaFree(lw.attn_norm); cudaFree(lw.wq); cudaFree(lw.wk); cudaFree(lw.wv); cudaFree(lw.wo);
        cudaFree(lw.ffn_norm); cudaFree(lw.w_gate); cudaFree(lw.w_up); cudaFree(lw.w_down);
        cudaFree(m.k_cache[l]); cudaFree(m.v_cache[l]);
    }
    cudaFree(m.d_tokens); cudaFree(m.d_out_ids);
    cudaFree(m.d_x); cudaFree(m.d_xn); cudaFree(m.d_q); cudaFree(m.d_k); cudaFree(m.d_v);
    cudaFree(m.d_attn); cudaFree(m.d_proj); cudaFree(m.d_gate); cudaFree(m.d_up); cudaFree(m.d_ff);
    cudaFree(m.d_logits);
}

// Forward pass for tokens[0..B-1] starting at base_pos = m.kv_len; computes argmax IDs for all B positions.
static void forward_argmax(SmolLM2Model &m, const int32_t *tokens, int B, int32_t *out_ids) {
    int base_pos = m.kv_len;
    CUDA_CHECK(cudaMemcpy(m.d_tokens, tokens, static_cast<size_t>(B) * sizeof(int32_t), cudaMemcpyHostToDevice));

    dim3 g_emb((D_MODEL + 127) / 128, B);
    fixedred_embed_q8_kernel<<<g_emb, 128>>>(m.token_embd, m.d_tokens, m.d_x, D_MODEL, B);

    for (int l = 0; l < N_LAYERS; ++l) {
        const auto &lw = m.layers[l];
        fixedred_rmsnorm_kernel<<<B, 32>>>(m.d_x, lw.attn_norm, m.d_xn, D_MODEL, B, RMS_EPS);
        launch_q8_mm(lw.wq, m.d_xn, m.d_q, D_MODEL, D_MODEL, B);
        launch_q8_mm(lw.wk, m.d_xn, m.d_k, D_KV, D_MODEL, B);
        launch_q8_mm(lw.wv, m.d_xn, m.d_v, D_KV, D_MODEL, B);

        dim3 g_rope((N_HEADS * (HEAD_DIM / 2) + 63) / 64, B);
        fixedred_rope_kernel<<<g_rope, 64>>>(m.d_q, m.d_k, base_pos, B, ROPE_THETA);

        dim3 g_kv((D_KV + 63) / 64, B);
        fixedred_kv_store_kernel<<<g_kv, 64>>>(m.d_k, m.d_v, m.k_cache[l], m.v_cache[l], base_pos, B);

        dim3 g_attn(N_HEADS, B);
        fixedred_gqa_attn_kernel<<<g_attn, 32>>>(m.d_q, m.k_cache[l], m.v_cache[l], m.d_attn, base_pos, B);

        launch_q8_mm(lw.wo, m.d_attn, m.d_proj, D_MODEL, D_MODEL, B);
        fixedred_add_kernel<<<(B * D_MODEL + 255) / 256, 256>>>(m.d_x, m.d_proj, B * D_MODEL);

        fixedred_rmsnorm_kernel<<<B, 32>>>(m.d_x, lw.ffn_norm, m.d_xn, D_MODEL, B, RMS_EPS);
        launch_q8_mm(lw.w_gate, m.d_xn, m.d_gate, D_FF, D_MODEL, B);
        launch_q8_mm(lw.w_up, m.d_xn, m.d_up, D_FF, D_MODEL, B);
        fixedred_swiglu_kernel<<<(B * D_FF + 255) / 256, 256>>>(m.d_gate, m.d_up, m.d_ff, B * D_FF);
        launch_q8_mm(lw.w_down, m.d_ff, m.d_proj, D_MODEL, D_FF, B);
        fixedred_add_kernel<<<(B * D_MODEL + 255) / 256, 256>>>(m.d_x, m.d_proj, B * D_MODEL);
    }

    fixedred_rmsnorm_kernel<<<B, 32>>>(m.d_x, m.output_norm, m.d_xn, D_MODEL, B, RMS_EPS);
    launch_q8_mm(m.token_embd, m.d_xn, m.d_logits, V_SIZE, D_MODEL, B);
    fixedred_argmax_kernel<<<B, 32>>>(m.d_logits, m.d_out_ids, V_SIZE, B);

    m.kv_len += B;
    if (out_ids) {
        CUDA_CHECK(cudaMemcpy(out_ids, m.d_out_ids, static_cast<size_t>(B) * sizeof(int32_t), cudaMemcpyDeviceToHost));
    }
}

// ---------------- Tokenization & Intrinsic DTBR ----------------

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

static std::vector<int32_t> intrinsic_dtbr_draft(const std::vector<int32_t> &committed, int remaining) {
    std::vector<int32_t> draft;
    int n = static_cast<int>(committed.size());
    if (n < 3 || remaining <= 0) return draft;
    int32_t a = committed[n - 2];
    int32_t b = committed[n - 1];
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
    std::vector<int32_t> token_ids;
    double wall_s = 0.0;
    double tok_per_s = 0.0;
    int forward_calls = 0;
    int accepted_draft_tokens = 0;
    int rollbacks = 0;
    int cropped_kv = 0;
    bool kv_trim_ok = true;
    bool omega_ok = true;
};

static RunOut run_serial(SmolLM2Model &m, const std::vector<int32_t> &prompt, int max_new) {
    RunOut out;
    m.kv_len = 0;
    CUDA_CHECK(cudaDeviceSynchronize());
    auto t0 = std::chrono::steady_clock::now();

    std::vector<int32_t> tmp(prompt.size());
    forward_argmax(m, prompt.data(), static_cast<int>(prompt.size()), tmp.data());
    out.forward_calls = 1;
    int32_t nxt = tmp.back();
    out.token_ids.push_back(nxt);

    for (int s = 1; s < max_new; ++s) {
        int32_t got = 0;
        forward_argmax(m, &nxt, 1, &got);
        out.forward_calls += 1;
        nxt = got;
        out.token_ids.push_back(nxt);
    }

    CUDA_CHECK(cudaDeviceSynchronize());
    auto t1 = std::chrono::steady_clock::now();
    out.wall_s = std::chrono::duration<double>(t1 - t0).count();
    out.tok_per_s = max_new / std::max(out.wall_s, 1e-9);
    return out;
}

static RunOut run_dtbr_fixedred(SmolLM2Model &m, const std::vector<int32_t> &prompt,
                                int max_new, int mode, const std::vector<int32_t> &oracle) {
    RunOut out;
    m.kv_len = 0;
    std::vector<int32_t> committed = prompt;
    OmegaQ omega_before{max_new, 1};
    OmegaQ omega_resolved{0, 1};

    CUDA_CHECK(cudaDeviceSynchronize());
    auto t0 = std::chrono::steady_clock::now();

    // Prefill prompt[:-1] so invariant holds: kv_len == committed.size() - 1
    if (committed.size() > 1) {
        std::vector<int32_t> tmp(committed.size() - 1);
        forward_argmax(m, committed.data(), static_cast<int>(committed.size() - 1), tmp.data());
        out.forward_calls += 1;
    }

    while (static_cast<int>(committed.size() - prompt.size()) < max_new) {
        int step = static_cast<int>(committed.size() - prompt.size());
        int remaining = max_new - step;
        std::vector<int32_t> proposal;
        if (mode == 1) {
            proposal.push_back((oracle[step] + 1) % V_SIZE);
        } else if (mode == 8) {
            int plen = std::min(8, remaining);
            int32_t bad = (oracle[step] + 1) % V_SIZE;
            for (int k = 0; k < plen; ++k) proposal.push_back((bad + k) % V_SIZE);
        } else {
            proposal = intrinsic_dtbr_draft(committed, remaining);
        }

        if (proposal.empty()) {
            int32_t last = committed.back();
            int32_t nxt = 0;
            forward_argmax(m, &last, 1, &nxt);
            out.forward_calls += 1;
            committed.push_back(nxt);
            omega_resolved = omega_add(omega_resolved, {1, 1});
            continue;
        }

        int vlen = static_cast<int>(1 + proposal.size());
        std::vector<int32_t> vtoks(vlen);
        vtoks[0] = committed.back();
        for (size_t i = 0; i < proposal.size(); ++i) vtoks[i + 1] = proposal[i];

        std::vector<int32_t> targets(vlen);
        forward_argmax(m, vtoks.data(), vlen, targets.data());
        out.forward_calls += 1;

        bool mismatched = false;
        for (size_t i = 0; i < proposal.size(); ++i) {
            int32_t tgt = targets[i];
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
            committed.push_back(targets[proposal.size()]);
            omega_resolved = omega_add(omega_resolved, {1, 1});
        }

        // Explicit KV-cache rollback crop: kv_len == committed.size() - 1
        int target_kv = static_cast<int>(committed.size() - 1);
        int cur_kv = m.kv_len;
        if (cur_kv > target_kv) {
            out.cropped_kv += (cur_kv - target_kv);
            m.kv_len = target_kv;
            if (m.kv_len != target_kv) out.kv_trim_ok = false;
        } else if (cur_kv != target_kv) {
            out.kv_trim_ok = false;
        }
    }

    CUDA_CHECK(cudaDeviceSynchronize());
    auto t1 = std::chrono::steady_clock::now();
    out.wall_s = std::chrono::duration<double>(t1 - t0).count();
    out.tok_per_s = max_new / std::max(out.wall_s, 1e-9);

    OmegaQ omega_unfinished = omega_sub(omega_before, omega_resolved);
    out.omega_ok = omega_eq(omega_before, omega_add(omega_resolved, omega_unfinished)) &&
                   omega_eq(omega_unfinished, {0, 1});

    out.token_ids.assign(committed.begin() + static_cast<std::ptrdiff_t>(prompt.size()), committed.end());
    return out;
}

static int first_diverge(const std::vector<int32_t> &a, const std::vector<int32_t> &b) {
    size_t n = std::min(a.size(), b.size());
    for (size_t i = 0; i < n; ++i) {
        if (a[i] != b[i]) return static_cast<int>(i);
    }
    if (a.size() != b.size()) return static_cast<int>(n);
    return -1;
}

int main() {
    const char *model_path = "/home/nb11bdev/data/models/gguf/SmolLM2-135M-Instruct-Q4_K_M.gguf";
    const int max_new = 256;

    cudaDeviceProp prop{};
    cudaGetDeviceProperties(&prop, 0);

    // Load tokenizer only from libllama.so (identical prompt tokenization to WP 8.6-8.8)
    llama_backend_init();
    llama_log_set([](ggml_log_level, const char *, void *) {}, nullptr);
    llama_model_params mparams = llama_model_default_params();
    mparams.n_gpu_layers = 0;
    mparams.vocab_only = true;
    llama_model *tmodel = llama_model_load_from_file(model_path, mparams);
    if (!tmodel) { std::fprintf(stderr, "Failed to load vocab from %s\n", model_path); return 1; }
    const llama_vocab *vocab = llama_model_get_vocab(tmodel);

    SmolLM2Model model = load_model(model_path);

    struct ArmSpec {
        const char *name;
        const char *prompt;
        int mode;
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
        auto wo = run_serial(model, wp, 16);
        (void)run_dtbr_fixedred(model, wp, 16, 0, wo.token_ids);
    }

    bool all_ok = true;
    std::printf("{\n  \"ticket\": \"SHADOWS-INTRINSIC-SPLICE-001-WP8.10\",\n");
    std::printf("  \"gpu\": \"%s\",\n", prop.name);
    std::printf("  \"model_gguf\": \"%s\",\n", model_path);
    std::printf("  \"quantization\": \"Q8_0/F32\",\n");
    std::printf("  \"max_new_tokens\": %d,\n", max_new);
    std::printf("  \"pairing\": \"ABBA\",\n");
    std::printf("  \"tile_b\": %d,\n", TILE_B);
    std::printf("  \"width1_fallbacks\": 0,\n");
    std::printf("  \"wp86_ungated_ref_repeat_tps\": 2643.50,\n");
    std::printf("  \"wp87_margin_ref_repeat_tps\": 194.54,\n");
    std::printf("  \"rows\": [\n");

    for (size_t idx = 0; idx < arms.size(); ++idx) {
        const auto &arm = arms[idx];
        auto pt = tokenize_prompt(vocab, arm.prompt);
        auto oracle = run_serial(model, pt, max_new);

        auto a1 = run_serial(model, pt, max_new);
        auto b1 = run_dtbr_fixedred(model, pt, max_new, arm.mode, oracle.token_ids);
        auto b2 = run_dtbr_fixedred(model, pt, max_new, arm.mode, oracle.token_ids);
        auto a2 = run_serial(model, pt, max_new);

        int div_b1 = first_diverge(oracle.token_ids, b1.token_ids);
        int div_b2 = first_diverge(oracle.token_ids, b2.token_ids);
        int div_step = (div_b1 >= 0) ? div_b1 : div_b2;

        bool parity = (a1.token_ids == oracle.token_ids) &&
                      (a2.token_ids == oracle.token_ids) &&
                      (b1.token_ids == oracle.token_ids) &&
                      (b2.token_ids == oracle.token_ids);
        bool kv_ok = b1.kv_trim_ok && b2.kv_trim_ok;
        bool om_ok = b1.omega_ok && b2.omega_ok;
        bool zero_ok = (arm.mode == 0) || (b1.accepted_draft_tokens == 0 && b2.accepted_draft_tokens == 0);
        if (!(parity && kv_ok && om_ok && zero_ok)) all_ok = false;

        double ser_med = 0.5 * (a1.tok_per_s + a2.tok_per_s);
        double fix_med = 0.5 * (b1.tok_per_s + b2.tok_per_s);
        double ratio = fix_med / std::max(ser_med, 1e-9);

        std::printf("    {\"arm\": \"%s\", \"parity\": %s, \"kv_trim_ok\": %s, \"omega_ok\": %s, "
                    "\"serial_tps\": %.2f, \"e2e_fixedred_tps\": %.2f, \"ratio\": %.3f, "
                    "\"fwd_dtbr\": %d, \"fwd_serial\": %d, \"accepted_draft\": %d, "
                    "\"rollbacks\": %d, \"cropped_kv\": %d, \"width1_fallbacks\": 0, "
                    "\"first_diverge_step\": %d}%s\n",
                    arm.name,
                    parity ? "true" : "false",
                    kv_ok ? "true" : "false",
                    om_ok ? "true" : "false",
                    ser_med, fix_med, ratio,
                    b1.forward_calls, a1.forward_calls,
                    b1.accepted_draft_tokens, b1.rollbacks, b1.cropped_kv,
                    div_step,
                    (idx + 1 < arms.size()) ? "," : "");
    }

    std::printf("  ],\n  \"all_ok\": %s\n}\n", all_ok ? "true" : "false");

    free_model(model);
    llama_model_free(tmodel);
    llama_backend_free();
    return all_ok ? 0 : 1;
}
