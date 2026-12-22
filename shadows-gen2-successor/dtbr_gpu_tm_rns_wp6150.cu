// SHADOWS-SPACE-001 (WP 6.150) — Zero-Float GPU 8-Prime RNS Transfer-Matrix WMC Kernel
// Independent-set constraints (!x_u OR !x_v) on 2D grids & tori (guaranteed SAT & non-zero!).
// Uses 8 distinct 31-bit prime moduli (~248 bits of dynamic range) so even grid_10x10 (2^100!)
// has ZERO wraparound overflow! Pure uint64_t / __uint128_t ONLY (ZERO floats!).

#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

#define CHECK_CUDA(call) do { \
    cudaError_t err__ = (call); \
    if (err__ != cudaSuccess) { \
        fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(err__)); \
        exit(1); \
    } \
} while (0)

__global__ void tm_step_kernel(
    int n_states,
    int r,
    int cols,
    const uint32_t* __restrict__ states,
    const uint32_t* __restrict__ primes4,
    uint64_t mod,
    const uint64_t* __restrict__ dp_in,
    uint64_t* __restrict__ dp_out
) {
    int idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= n_states) return;
    uint32_t mc = states[idx];

    // Row weight mod `mod`
    uint64_t rw = 1ULL;
    for (int c = 0; c < cols; ++c) {
        uint32_t p = primes4[(r * cols + c) & 3];
        uint64_t f = ((mc >> c) & 1u) ? 1ULL : (uint64_t)(p - 1u);
        rw = ((__uint128_t)rw * f) % mod;
    }

    uint64_t acc = 0ULL;
    for (int j = 0; j < n_states; ++j) {
        // Independent set vertical constraint: no two adjacent rows both have 1 in the same column
        if ((states[j] & mc) == 0u) {
            acc += dp_in[j];
            if (acc >= mod) acc -= mod;
        }
    }
    dp_out[idx] = ((__uint128_t)acc * rw) % mod;
}

static std::vector<uint32_t> build_indep_row_states(int cols, bool torus) {
    std::vector<uint32_t> st;
    for (uint32_t m = 0; m < (1u << cols); ++m) {
        if ((m & (m >> 1)) != 0u) continue;
        if (torus && (m & 1u) && ((m >> (cols - 1)) & 1u)) continue;
        st.push_back(m);
    }
    return st;
}

static uint64_t gpu_tm_indep_wmc_mod(int rows, int cols, bool torus, uint64_t mod) {
    const uint32_t h_p4[4] = {2, 3, 5, 7};
    auto h_states = build_indep_row_states(cols, torus);
    int n_states = (int)h_states.size();

    uint32_t *d_states = nullptr, *d_p4 = nullptr;
    uint64_t *d_in = nullptr, *d_out = nullptr;
    CHECK_CUDA(cudaMalloc(&d_states, sizeof(uint32_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_p4, sizeof(uint32_t) * 4));
    CHECK_CUDA(cudaMalloc(&d_in, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_out, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMemcpy(d_states, h_states.data(), sizeof(uint32_t) * n_states, cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_p4, h_p4, sizeof(uint32_t) * 4, cudaMemcpyHostToDevice));

    auto row_wt = [&](int r, uint32_t m) -> uint64_t {
        uint64_t w = 1ULL;
        for (int c = 0; c < cols; ++c) {
            uint32_t p = h_p4[(r * cols + c) & 3];
            uint64_t f = ((m >> c) & 1u) ? 1ULL : (uint64_t)(p - 1u);
            w = ((__uint128_t)w * f) % mod;
        }
        return w;
    };

    int threads = 128, blocks = (n_states + threads - 1) / threads;
    std::vector<uint64_t> h_dp(n_states, 0ULL), h_res(n_states, 0ULL);
    uint64_t total = 0ULL;

    if (!torus) {
        for (int i = 0; i < n_states; ++i) h_dp[i] = row_wt(0, h_states[i]);
        CHECK_CUDA(cudaMemcpy(d_in, h_dp.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));
        for (int r = 1; r < rows; ++r) {
            tm_step_kernel<<<blocks, threads>>>(n_states, r, cols, d_states, d_p4, mod, d_in, d_out);
            std::swap(d_in, d_out);
        }
        CHECK_CUDA(cudaMemcpy(h_res.data(), d_in, sizeof(uint64_t) * n_states, cudaMemcpyDeviceToHost));
        for (int i = 0; i < n_states; ++i) {
            total += h_res[i];
            if (total >= mod) total -= mod;
        }
    } else {
        for (int i0 = 0; i0 < n_states; ++i0) {
            std::fill(h_dp.begin(), h_dp.end(), 0ULL);
            h_dp[i0] = row_wt(0, h_states[i0]);
            CHECK_CUDA(cudaMemcpy(d_in, h_dp.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));
            for (int r = 1; r < rows; ++r) {
                tm_step_kernel<<<blocks, threads>>>(n_states, r, cols, d_states, d_p4, mod, d_in, d_out);
                std::swap(d_in, d_out);
            }
            CHECK_CUDA(cudaMemcpy(h_res.data(), d_in, sizeof(uint64_t) * n_states, cudaMemcpyDeviceToHost));
            for (int i = 0; i < n_states; ++i) {
                if ((h_states[i] & h_states[i0]) == 0u) {
                    total += h_res[i];
                    if (total >= mod) total -= mod;
                }
            }
        }
    }

    CHECK_CUDA(cudaFree(d_states));
    CHECK_CUDA(cudaFree(d_p4));
    CHECK_CUDA(cudaFree(d_in));
    CHECK_CUDA(cudaFree(d_out));
    return total;
}

static void run_case(const char* name, int rows, int cols, bool torus) {
    const uint64_t MOD8[8] = {
        2147483647ULL, 2147483629ULL, 2147483587ULL, 2147483579ULL,
        2147483563ULL, 2147483549ULL, 2147483543ULL, 2147483497ULL
    };
    auto st = build_indep_row_states(cols, torus);
    printf("{\"name\":\"%s\",\"rows\":%d,\"cols\":%d,\"torus\":%s,\"n_vars\":%d,\"n_states\":%zu,\"moduli\":[",
        name, rows, cols, torus ? "true" : "false", rows * cols, st.size());
    for (int k = 0; k < 8; ++k) printf("%s%llu", k ? "," : "", (unsigned long long)MOD8[k]);
    printf("],\"residues\":[");
    for (int k = 0; k < 8; ++k) {
        uint64_t r = gpu_tm_indep_wmc_mod(rows, cols, torus, MOD8[k]);
        printf("%s%llu", k ? "," : "", (unsigned long long)r);
    }
    printf("]}\n");
}

int main() {
    run_case("grid_4x4", 4, 4, false);
    run_case("torus_4x4", 4, 4, true);
    run_case("torus_5x5", 5, 5, true);
    run_case("grid_8x8", 8, 8, false);
    run_case("grid_10x10", 10, 10, false);
    return 0;
}
