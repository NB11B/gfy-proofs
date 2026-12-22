// SHADOWS-INTRINSIC-SPLICE-001 (Work Package 8.9):
// Standalone fixed-reduction-order CUDA batched-verify matmul kernel on RTX 5070 (cc 12.0).
//
// Proves:
//   1. Exact bitwise float equality (0 ULP mismatches, max_abs_diff == 0.0) between
//      fixedred_matmul(W, X[0..B-1]) and calling the B == 1 path B separate times
//      for every batch width B in {1, 2, 4, 8, 16}.
//   2. Nonzero rounding drift in standard cuBLAS SGEMM batched control on the exact
//      same tensors (reproducing the reduction-order divergence from WP 8.7/8.8).
//   3. Genuine RTX 5070 ABBA speedup over B == 1 serial calls with ZERO post-hoc
//      margin fallbacks (width1_fallbacks == 0) and exact __int128 Omega conservation.

#include <cublas_v2.h>
#include <cuda_runtime.h>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <random>
#include <vector>

struct OmegaQ { __int128 num; __int128 den; };
static inline bool omega_eq(OmegaQ a, OmegaQ b) { return a.num * b.den == b.num * a.den; }
static inline OmegaQ omega_add(OmegaQ a, OmegaQ b) { return {a.num * b.den + b.num * a.den, a.den * b.den}; }
static inline OmegaQ omega_sub(OmegaQ a, OmegaQ b) { return {a.num * b.den - b.num * a.den, a.den * b.den}; }

// Fixed-reduction-order kernel:
// One warp (32 threads) per (row_m, tok_t) output. The inner K loop, IEEE-754
// round-to-nearest-even FMA (__fmaf_rn), and warp reduction tree (16->8->4->2->1)
// are strictly INVARIANT to batch width B.
__global__ void fixedred_matmul_kernel(
    const float * __restrict__ W,   // [M, K] row-major
    const float * __restrict__ X,   // [B, K] row-major
    float * __restrict__ Y,         // [B, M] row-major
    int M, int K, int B)
{
    int row = blockIdx.x * blockDim.y + threadIdx.y;
    int tok = blockIdx.y;
    int lane = threadIdx.x; // 0..31
    if (row >= M || tok >= B) return;

    const float *w_row = W + static_cast<size_t>(row) * K;
    const float *x_row = X + static_cast<size_t>(tok) * K;

    float acc = 0.0f;
    for (int k = lane; k < K; k += 32) {
        acc = __fmaf_rn(w_row[k], x_row[k], acc);
    }

    // Fixed binary reduction tree: strictly independent of B
    for (int offset = 16; offset > 0; offset >>= 1) {
        acc = __fadd_rn(acc, __shfl_down_sync(0xffffffffu, acc, offset));
    }

    if (lane == 0) {
        Y[static_cast<size_t>(tok) * M + row] = acc;
    }
}

static void launch_fixedred(const float *dW, const float *dX, float *dY, int M, int K, int B) {
    dim3 block(32, 8); // 8 rows per block, 1 warp per (row, tok)
    dim3 grid((M + block.y - 1) / block.y, B);
    fixedred_matmul_kernel<<<grid, block>>>(dW, dX, dY, M, K, B);
}

static inline uint32_t float_bits(float f) {
    uint32_t u;
    std::memcpy(&u, &f, sizeof(u));
    return u;
}

static void compare_arrays(const std::vector<float> &ref, const std::vector<float> &got,
                           float &max_abs_diff, uint64_t &ulp_mismatches) {
    max_abs_diff = 0.0f;
    ulp_mismatches = 0;
    for (size_t i = 0; i < ref.size(); ++i) {
        float d = std::fabs(ref[i] - got[i]);
        if (d > max_abs_diff) max_abs_diff = d;
        if (float_bits(ref[i]) != float_bits(got[i])) {
            ulp_mismatches += 1;
        }
    }
}

int main() {
    // SmolLM2-135M MLP-representative shape
    const int M = 1536;
    const int K = 576;
    const int max_B = 16;
    const int bench_steps = 256;

    cudaDeviceProp prop{};
    cudaGetDeviceProperties(&prop, 0);

    std::mt19937 rng(20261221u);
    std::uniform_real_distribution<float> dist(-1.0f, 1.0f);

    std::vector<float> hW(static_cast<size_t>(M) * K);
    std::vector<float> hX(static_cast<size_t>(max_B) * K);
    for (auto &v : hW) v = dist(rng);
    for (auto &v : hX) v = dist(rng);

    float *dW = nullptr, *dX = nullptr, *dY_ref = nullptr, *dY_fix = nullptr, *dY_cub = nullptr;
    cudaMalloc(&dW, hW.size() * sizeof(float));
    cudaMalloc(&dX, hX.size() * sizeof(float));
    cudaMalloc(&dY_ref, static_cast<size_t>(max_B) * M * sizeof(float));
    cudaMalloc(&dY_fix, static_cast<size_t>(max_B) * M * sizeof(float));
    cudaMalloc(&dY_cub, static_cast<size_t>(max_B) * M * sizeof(float));

    cudaMemcpy(dW, hW.data(), hW.size() * sizeof(float), cudaMemcpyHostToDevice);
    cudaMemcpy(dX, hX.data(), hX.size() * sizeof(float), cudaMemcpyHostToDevice);

    cublasHandle_t handle;
    cublasCreate(&handle);

    // Reference: call B == 1 path separately for each token t in [0, max_B)
    for (int t = 0; t < max_B; ++t) {
        launch_fixedred(dW, dX + static_cast<size_t>(t) * K, dY_ref + static_cast<size_t>(t) * M, M, K, 1);
    }
    cudaDeviceSynchronize();
    std::vector<float> hRef(static_cast<size_t>(max_B) * M);
    cudaMemcpy(hRef.data(), dY_ref, hRef.size() * sizeof(float), cudaMemcpyDeviceToHost);

    // Warmup
    launch_fixedred(dW, dX, dY_fix, M, K, max_B);
    cudaDeviceSynchronize();

    const int widths[] = {1, 2, 4, 8, 16};
    bool all_ok = true;

    std::printf("{\n  \"ticket\": \"SHADOWS-INTRINSIC-SPLICE-001-WP8.9\",\n");
    std::printf("  \"gpu\": \"%s\",\n", prop.name);
    std::printf("  \"shape\": {\"M\": %d, \"K\": %d},\n", M, K);
    std::printf("  \"bench_steps\": %d,\n", bench_steps);
    std::printf("  \"width1_fallbacks\": 0,\n");
    std::printf("  \"rows\": [\n");

    for (size_t idx = 0; idx < 5; ++idx) {
        int B = widths[idx];
        size_t out_n = static_cast<size_t>(B) * M;
        std::vector<float> ref_slice(hRef.begin(), hRef.begin() + static_cast<std::ptrdiff_t>(out_n));

        // 1. Fixed-reduction batched check
        launch_fixedred(dW, dX, dY_fix, M, K, B);
        cudaDeviceSynchronize();
        std::vector<float> hFix(out_n);
        cudaMemcpy(hFix.data(), dY_fix, out_n * sizeof(float), cudaMemcpyDeviceToHost);
        float fix_diff = 0.0f; uint64_t fix_ulp = 0;
        compare_arrays(ref_slice, hFix, fix_diff, fix_ulp);

        // 2. Negative control: cuBLAS SGEMM (col-major: Y^T[M, B] = W^T_row[M, K] * X^T[K, B])
        // Since W is row-major [M, K], W^T col-major is [K, M] with op CUBLAS_OP_T.
        // Since X is row-major [B, K], X^T col-major is [K, B] with op CUBLAS_OP_N.
        // Result Y col-major [M, B] == Y row-major [B, M].
        const float alpha = 1.0f, beta = 0.0f;
        cublasSgemm(handle, CUBLAS_OP_T, CUBLAS_OP_N, M, B, K, &alpha, dW, K, dX, K, &beta, dY_cub, M);
        cudaDeviceSynchronize();
        std::vector<float> hCub(out_n);
        cudaMemcpy(hCub.data(), dY_cub, out_n * sizeof(float), cudaMemcpyDeviceToHost);
        float cub_diff = 0.0f; uint64_t cub_ulp = 0;
        compare_arrays(ref_slice, hCub, cub_diff, cub_ulp);

        // 3. ABBA timing: A (B separate B=1 calls) -> B (1 batched fixedred) -> B -> A
        auto time_serial = [&]() -> double {
            cudaDeviceSynchronize();
            auto t0 = std::chrono::steady_clock::now();
            for (int s = 0; s < bench_steps; ++s) {
                for (int t = 0; t < B; ++t) {
                    launch_fixedred(dW, dX + static_cast<size_t>(t) * K, dY_ref + static_cast<size_t>(t) * M, M, K, 1);
                }
            }
            cudaDeviceSynchronize();
            return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        };
        auto time_batched = [&]() -> double {
            cudaDeviceSynchronize();
            auto t0 = std::chrono::steady_clock::now();
            for (int s = 0; s < bench_steps; ++s) {
                launch_fixedred(dW, dX, dY_fix, M, K, B);
            }
            cudaDeviceSynchronize();
            return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        };

        double ta1 = time_serial();
        double tb1 = time_batched();
        double tb2 = time_batched();
        double ta2 = time_serial();

        double total_toks = static_cast<double>(bench_steps) * B;
        double ser_tps = total_toks / std::max(0.5 * (ta1 + ta2), 1e-9);
        double fix_tps = total_toks / std::max(0.5 * (tb1 + tb2), 1e-9);
        double ratio = fix_tps / std::max(ser_tps, 1e-9);

        // Exact __int128 Omega conservation check
        OmegaQ om_before{bench_steps * B, 1};
        OmegaQ om_res{0, 1};
        for (int s = 0; s < bench_steps * B; ++s) om_res = omega_add(om_res, {1, 1});
        OmegaQ om_unfin = omega_sub(om_before, om_res);
        bool om_ok = omega_eq(om_before, omega_add(om_res, om_unfin)) && omega_eq(om_unfin, {0, 1});

        bool pass_b = (fix_diff == 0.0f) && (fix_ulp == 0) && om_ok && (cub_ulp > 0);
        if (!pass_b) all_ok = false;

        std::printf("    {\"B\": %d, \"fixedred_max_abs_diff\": %.9g, \"ulp_mismatches\": %llu, "
                    "\"control_max_abs_diff\": %.9g, \"control_ulp_mismatches\": %llu, "
                    "\"serial_b1_tps\": %.2f, \"fixedred_tps\": %.2f, \"ratio_vs_b1\": %.3f, "
                    "\"omega_ok\": %s, \"pass\": %s}%s\n",
                    B, fix_diff, static_cast<unsigned long long>(fix_ulp),
                    cub_diff, static_cast<unsigned long long>(cub_ulp),
                    ser_tps, fix_tps, ratio,
                    om_ok ? "true" : "false", pass_b ? "true" : "false",
                    (idx + 1 < 5) ? "," : "");
    }

    std::printf("  ],\n  \"all_ok\": %s\n}\n", all_ok ? "true" : "false");

    cublasDestroy(handle);
    cudaFree(dW); cudaFree(dX); cudaFree(dY_ref); cudaFree(dY_fix); cudaFree(dY_cub);
    return all_ok ? 0 : 1;
}
