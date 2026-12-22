// SHADOWS-SPACE-001 (WP 6.148) — 128-Bit (uint64_t[2]) Multi-Heuristic GPU Bitmask Sweep
// Pure integer bitmasks + __popcll ONLY (zero FP32, zero FP64, zero cuRAND).
// Scales cleanly past n=64 to grid_8x8 (n=64), grid_9x9 (n=81), and grid_10x10 (n=100)!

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

struct B128 {
    uint64_t lo;
    uint64_t hi;
};

__device__ __host__ __forceinline__ B128 b128_zero() { return {0ULL, 0ULL}; }
__device__ __host__ __forceinline__ B128 b128_bit(int i) {
    return (i < 64) ? B128{1ULL << i, 0ULL} : B128{0ULL, 1ULL << (i - 64)};
}
__device__ __host__ __forceinline__ B128 b128_or(B128 a, B128 b) { return {a.lo | b.lo, a.hi | b.hi}; }
__device__ __host__ __forceinline__ B128 b128_and(B128 a, B128 b) { return {a.lo & b.lo, a.hi & b.hi}; }
__device__ __host__ __forceinline__ B128 b128_xor(B128 a, B128 b) { return {a.lo ^ b.lo, a.hi ^ b.hi}; }
__device__ __host__ __forceinline__ B128 b128_andnot(B128 a, B128 b) { return {a.lo & ~b.lo, a.hi & ~b.hi}; }
__device__ __host__ __forceinline__ bool b128_nonzero(B128 a) { return (a.lo | a.hi) != 0ULL; }
__device__ __forceinline__ int b128_pop(B128 a) { return __popcll(a.lo) + __popcll(a.hi); }
__device__ __forceinline__ B128 b128_all(int n) {
    if (n <= 64) return {(n == 64) ? ~0ULL : ((1ULL << n) - 1ULL), 0ULL};
    return {~0ULL, (n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL)};
}

__device__ __forceinline__ int b128_frontier(const B128* adj, B128 cand, B128 all_m) {
    B128 outside = b128_xor(all_m, cand);
    int f = 0;
    uint64_t m = cand.lo;
    while (m) {
        int u = __ffsll(m) - 1;
        m &= (m - 1ULL);
        if (b128_nonzero(b128_and(adj[u], outside))) ++f;
    }
    m = cand.hi;
    while (m) {
        int u = __ffsll(m) - 1 + 64;
        m &= (m - 1ULL);
        if (b128_nonzero(b128_and(adj[u], outside))) ++f;
    }
    return f;
}

__global__ void u128_sweep_kernel(
    int n,
    int n_trials,
    const B128* __restrict__ base_adj,
    uint32_t* __restrict__ out_mcw,
    uint32_t* __restrict__ out_nat
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_trials) return;

    uint8_t perm[104];
    for (int i = 0; i < n; ++i) perm[i] = (uint8_t)i;
    uint64_t state = 0x517CC1B727220A95ULL ^ ((uint64_t)(tid + 1) * 0xBF58476D1CE4E5B9ULL);
    for (int i = n - 1; i > 0; --i) {
        state = state * 6364136223846793005ULL + 1442695040888963407ULL;
        int j = (int)((state >> 32) % (uint64_t)(i + 1));
        uint8_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }

    B128 adj[104];
    for (int i = 0; i < n; ++i) adj[i] = b128_zero();
    for (int u = 0; u < n; ++u) {
        int pu = perm[u];
        uint64_t m = base_adj[u].lo;
        while (m) {
            int v = __ffsll(m) - 1;
            m &= (m - 1ULL);
            adj[pu] = b128_or(adj[pu], b128_bit(perm[v]));
        }
        m = base_adj[u].hi;
        while (m) {
            int v = __ffsll(m) - 1 + 64;
            m &= (m - 1ULL);
            adj[pu] = b128_or(adj[pu], b128_bit(perm[v]));
        }
    }
    B128 all_m = b128_all(n);

    // 1. Natural (shuffled)
    B128 chosen = b128_zero();
    int mx_nat = 0;
    for (int i = 0; i < n; ++i) {
        chosen = b128_or(chosen, b128_bit(i));
        int f = b128_frontier(adj, chosen, all_m);
        if (f > mx_nat) mx_nat = f;
    }
    out_nat[tid] = (uint32_t)mx_nat;

    // 2. Greedy min_cut_width (pure 128-bit bitmasks!)
    chosen = b128_zero();
    B128 rem = all_m;
    int mx_mcw = 0;
    for (int step = 0; step < n; ++step) {
        int best_v = -1, best_f = 1000000, best_deg = 1000000;
        uint64_t rm = rem.lo;
        while (rm) {
            int v = __ffsll(rm) - 1;
            rm &= (rm - 1ULL);
            int f = b128_frontier(adj, b128_or(chosen, b128_bit(v)), all_m);
            int deg = b128_pop(b128_and(adj[v], rem));
            if (f < best_f || (f == best_f && (deg < best_deg || (deg == best_deg && v < best_v)))) {
                best_f = f; best_deg = deg; best_v = v;
            }
        }
        rm = rem.hi;
        while (rm) {
            int v = __ffsll(rm) - 1 + 64;
            rm &= (rm - 1ULL);
            int f = b128_frontier(adj, b128_or(chosen, b128_bit(v)), all_m);
            int deg = b128_pop(b128_and(adj[v], rem));
            if (f < best_f || (f == best_f && (deg < best_deg || (deg == best_deg && v < best_v)))) {
                best_f = f; best_deg = deg; best_v = v;
            }
        }
        chosen = b128_or(chosen, b128_bit(best_v));
        rem = b128_xor(rem, b128_bit(best_v));
        if (best_f > mx_mcw) mx_mcw = best_f;
    }
    out_mcw[tid] = (uint32_t)mx_mcw;
}

static std::vector<B128> build_grid2d(int rows, int cols) {
    int n = rows * cols;
    std::vector<B128> adj(n, b128_zero());
    auto add_e = [&](int u, int v) {
        adj[u] = b128_or(adj[u], b128_bit(v));
        adj[v] = b128_or(adj[v], b128_bit(u));
    };
    for (int r = 0; r < rows; ++r) {
        for (int c = 0; c < cols; ++c) {
            int u = r * cols + c;
            if (c + 1 < cols) add_e(u, r * cols + c + 1);
            if (r + 1 < rows) add_e(u, (r + 1) * cols + c);
        }
    }
    return adj;
}

static void run_topo(const char* name, int rows, int cols, int n_trials) {
    int n = rows * cols;
    auto h_adj = build_grid2d(rows, cols);
    B128* d_adj = nullptr;
    uint32_t *d_mcw = nullptr, *d_nat = nullptr;
    CHECK_CUDA(cudaMalloc(&d_adj, sizeof(B128) * n));
    CHECK_CUDA(cudaMalloc(&d_mcw, sizeof(uint32_t) * n_trials));
    CHECK_CUDA(cudaMalloc(&d_nat, sizeof(uint32_t) * n_trials));
    CHECK_CUDA(cudaMemcpy(d_adj, h_adj.data(), sizeof(B128) * n, cudaMemcpyHostToDevice));

    int threads = 64, blocks = (n_trials + threads - 1) / threads;
    u128_sweep_kernel<<<blocks, threads>>>(n, n_trials, d_adj, d_mcw, d_nat);
    CHECK_CUDA(cudaDeviceSynchronize());

    std::vector<uint32_t> mcw(n_trials), nat(n_trials);
    CHECK_CUDA(cudaMemcpy(mcw.data(), d_mcw, sizeof(uint32_t) * n_trials, cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(nat.data(), d_nat, sizeof(uint32_t) * n_trials, cudaMemcpyDeviceToHost));

    uint32_t mcw_min = 999999, mcw_max = 0;
    uint64_t mcw_sum = 0, nat_sum = 0;
    int wins = 0;
    for (int i = 0; i < n_trials; ++i) {
        if (mcw[i] < mcw_min) mcw_min = mcw[i];
        if (mcw[i] > mcw_max) mcw_max = mcw[i];
        mcw_sum += mcw[i];
        nat_sum += nat[i];
        if (mcw[i] < nat[i]) ++wins;
    }
    printf("{\"name\":\"%s\",\"n_vars\":%d,\"trials\":%d,\"mcw_min\":%u,\"mcw_max\":%u,\"mcw_sum\":%llu,\"nat_sum\":%llu,\"mcw_strict_wins\":%d}\n",
        name, n, n_trials, mcw_min, mcw_max,
        (unsigned long long)mcw_sum, (unsigned long long)nat_sum, wins);

    CHECK_CUDA(cudaFree(d_adj));
    CHECK_CUDA(cudaFree(d_mcw));
    CHECK_CUDA(cudaFree(d_nat));
}

int main() {
    const int n_trials = 512;
    run_topo("grid_8x8", 8, 8, n_trials);
    run_topo("grid_9x9", 9, 9, n_trials);
    run_topo("grid_10x10", 10, 10, n_trials);
    return 0;
}
