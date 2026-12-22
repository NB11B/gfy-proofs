// SHADOWS-SPACE-001 (WP 6.159) — Zero-Float GPU 32-Prime RNS Transfer-Matrix WMC (~992 bits!)
// Independent-set constraints (!x_u OR !x_v) on grid_16x16 (2^256, 2,584 states) and
// grid_18x18 (2^324, 6,765 Fibonacci states!). Pure uint64_t / __uint128_t ONLY (ZERO floats!).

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

__global__ void tm_step_kernel32(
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

    uint64_t rw = 1ULL;
    for (int c = 0; c < cols; ++c) {
        uint32_t p = primes4[(r * cols + c) & 3];
        uint64_t f = ((mc >> c) & 1u) ? 1ULL : (uint64_t)(p - 1u);
        rw = ((__uint128_t)rw * f) % mod;
    }

    uint64_t acc = 0ULL;
    for (int j = 0; j < n_states; ++j) {
        if ((states[j] & mc) == 0u) {
            acc += dp_in[j];
            if (acc >= mod) acc -= mod;
        }
    }
    dp_out[idx] = ((__uint128_t)acc * rw) % mod;
}

static std::vector<uint32_t> build_indep_row_states(int cols) {
    std::vector<uint32_t> st;
    for (uint32_t m = 0; m < (1u << cols); ++m) {
        if ((m & (m >> 1)) != 0u) continue;
        st.push_back(m);
    }
    return st;
}

static uint64_t gpu_tm_mod(int rows, int cols, uint64_t mod, const std::vector<uint32_t>& h_states,
                           uint32_t* d_states, uint32_t* d_p4, uint64_t* d_in, uint64_t* d_out) {
    const uint32_t h_p4[4] = {2, 3, 5, 7};
    int n_states = (int)h_states.size();
    std::vector<uint64_t> h_dp(n_states, 0ULL), h_res(n_states, 0ULL);
    for (int i = 0; i < n_states; ++i) {
        uint64_t w = 1ULL;
        uint32_t mc = h_states[i];
        for (int c = 0; c < cols; ++c) {
            uint32_t p = h_p4[c & 3];
            uint64_t f = ((mc >> c) & 1u) ? 1ULL : (uint64_t)(p - 1u);
            w = ((__uint128_t)w * f) % mod;
        }
        h_dp[i] = w;
    }
    CHECK_CUDA(cudaMemcpy(d_in, h_dp.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));
    int threads = 128, blocks = (n_states + threads - 1) / threads;
    for (int r = 1; r < rows; ++r) {
        tm_step_kernel32<<<blocks, threads>>>(n_states, r, cols, d_states, d_p4, mod, d_in, d_out);
        std::swap(d_in, d_out);
    }
    CHECK_CUDA(cudaMemcpy(h_res.data(), d_in, sizeof(uint64_t) * n_states, cudaMemcpyDeviceToHost));
    uint64_t total = 0ULL;
    for (int i = 0; i < n_states; ++i) {
        total += h_res[i];
        if (total >= mod) total -= mod;
    }
    return total;
}

static void run_case(const char* name, int rows, int cols) {
    // 32 distinct primes strictly < 2^31 (verified in Python CRT script!)
    const uint64_t MOD32[32] = {
        2147483647ULL, 2147483629ULL, 2147483587ULL, 2147483579ULL,
        2147483563ULL, 2147483549ULL, 2147483543ULL, 2147483497ULL,
        2147483489ULL, 2147483477ULL, 2147483423ULL, 2147483399ULL,
        2147483353ULL, 2147483323ULL, 2147483269ULL, 2147483249ULL,
        2147483237ULL, 2147483179ULL, 2147483171ULL, 2147483137ULL,
        2147483123ULL, 2147483077ULL, 2147483069ULL, 2147483059ULL,
        2147483053ULL, 2147483033ULL, 2147483029ULL, 2147482951ULL,
        2147482949ULL, 2147482943ULL, 2147482937ULL, 2147482921ULL
    };
    const uint32_t h_p4[4] = {2, 3, 5, 7};
    auto h_states = build_indep_row_states(cols);
    int n_states = (int)h_states.size();

    uint32_t *d_states = nullptr, *d_p4 = nullptr;
    uint64_t *d_in = nullptr, *d_out = nullptr;
    CHECK_CUDA(cudaMalloc(&d_states, sizeof(uint32_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_p4, sizeof(uint32_t) * 4));
    CHECK_CUDA(cudaMalloc(&d_in, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_out, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMemcpy(d_states, h_states.data(), sizeof(uint32_t) * n_states, cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_p4, h_p4, sizeof(uint32_t) * 4, cudaMemcpyHostToDevice));

    printf("{\"name\":\"%s\",\"rows\":%d,\"cols\":%d,\"n_vars\":%d,\"n_states\":%d,\"moduli\":[",
        name, rows, cols, rows * cols, n_states);
    for (int k = 0; k < 32; ++k) printf("%s%llu", k ? "," : "", (unsigned long long)MOD32[k]);
    printf("],\"residues\":[");
    for (int k = 0; k < 32; ++k) {
        uint64_t r = gpu_tm_mod(rows, cols, MOD32[k], h_states, d_states, d_p4, d_in, d_out);
        printf("%s%llu", k ? "," : "", (unsigned long long)r);
    }
    printf("]}\n");

    CHECK_CUDA(cudaFree(d_states));
    CHECK_CUDA(cudaFree(d_p4));
    CHECK_CUDA(cudaFree(d_in));
    CHECK_CUDA(cudaFree(d_out));
}

int main() {
    run_case("grid_16x16", 16, 16);
    run_case("grid_18x18", 18, 18);
    return 0;
}
