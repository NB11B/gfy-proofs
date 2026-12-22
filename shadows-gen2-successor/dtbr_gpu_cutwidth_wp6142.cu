// SHADOWS-SPACE-001 (WP 6.142) — Zero-Float CUDA Bitmask Cut-Width Parallel Permutation Sweeper
// Pure uint64_t bitmasks + __popcll ONLY (zero FP32, zero FP64, zero cuRAND).
// Sweeps 1,024 deterministic LCG permutations per topology across:
//   - grid_5x5  (n=25)
//   - torus_5x5 (n=25)
//   - grid_6x6  (n=36)
//   - torus_6x6 (n=36)

#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#define CHECK_CUDA(call) do { \
    cudaError_t err__ = (call); \
    if (err__ != cudaSuccess) { \
        fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(err__)); \
        exit(1); \
    } \
} while (0)

__device__ __forceinline__ int popcount64(uint64_t x) {
    return __popcll(x);
}

__global__ void sweep_cutwidth_kernel(
    int n,
    int n_trials,
    const uint64_t* __restrict__ base_adj,
    uint32_t* __restrict__ out_mcw_frontier,
    uint32_t* __restrict__ out_nat_frontier
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_trials) return;

    // Deterministic Fisher-Yates permutation using fixed-seed 64-bit LCG (zero RNG lib).
    uint8_t perm[64];
    for (int i = 0; i < n; ++i) perm[i] = (uint8_t)i;
    uint64_t state = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)(tid + 1) * 0xBF58476D1CE4E5B9ULL);
    for (int i = n - 1; i > 0; --i) {
        state = state * 6364136223846793005ULL + 1442695040888963407ULL;
        int j = (int)((state >> 32) % (uint64_t)(i + 1));
        uint8_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }

    // Relabel adjacency bitmasks under perm
    uint64_t adj[64];
    for (int i = 0; i < n; ++i) adj[i] = 0ULL;
    for (int u = 0; u < n; ++u) {
        uint64_t m = base_adj[u];
        int pu = perm[u];
        while (m) {
            int v = __ffsll(m) - 1;
            m &= (m - 1ULL);
            adj[pu] |= (1ULL << perm[v]);
        }
    }

    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);

    // 1. Natural (shuffled) order max vertex frontier
    uint64_t chosen_nat = 0ULL;
    int max_nat = 0;
    for (int i = 0; i < n; ++i) {
        chosen_nat |= (1ULL << i);
        uint64_t outside = all_mask ^ chosen_nat;
        int f = 0;
        uint64_t cm = chosen_nat;
        while (cm) {
            int u = __ffsll(cm) - 1;
            cm &= (cm - 1ULL);
            if (adj[u] & outside) ++f;
        }
        if (f > max_nat) max_nat = f;
    }
    out_nat_frontier[tid] = (uint32_t)max_nat;

    // 2. Greedy min_cut_width order using pure uint64_t bitmasks
    uint64_t chosen = 0ULL;
    uint64_t rem = all_mask;
    int max_mcw = 0;
    for (int step = 0; step < n; ++step) {
        int best_v = -1;
        int best_f = 1000000;
        int best_deg = 1000000;
        uint64_t rm = rem;
        while (rm) {
            int v = __ffsll(rm) - 1;
            rm &= (rm - 1ULL);
            uint64_t cand = chosen | (1ULL << v);
            uint64_t outside = all_mask ^ cand;
            int f = 0;
            uint64_t cm = cand;
            while (cm) {
                int u = __ffsll(cm) - 1;
                cm &= (cm - 1ULL);
                if (adj[u] & outside) ++f;
            }
            int deg = popcount64(adj[v] & rem);
            if (f < best_f || (f == best_f && (deg < best_deg || (deg == best_deg && v < best_v)))) {
                best_f = f;
                best_deg = deg;
                best_v = v;
            }
        }
        chosen |= (1ULL << best_v);
        rem ^= (1ULL << best_v);
        if (best_f > max_mcw) max_mcw = best_f;
    }
    out_mcw_frontier[tid] = (uint32_t)max_mcw;
}

static std::vector<uint64_t> build_grid_adj(int rows, int cols, bool torus) {
    int n = rows * cols;
    std::vector<uint64_t> adj(n, 0ULL);
    auto add_edge = [&](int u, int v) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    };
    for (int r = 0; r < rows; ++r) {
        for (int c = 0; c < cols; ++c) {
            int u = r * cols + c;
            if (c + 1 < cols) add_edge(u, r * cols + c + 1);
            else if (torus) add_edge(u, r * cols);
            if (r + 1 < rows) add_edge(u, (r + 1) * cols + c);
            else if (torus) add_edge(u, c);
        }
    }
    return adj;
}

static void run_topology(const char* name, int rows, int cols, bool torus, int n_trials) {
    int n = rows * cols;
    std::vector<uint64_t> h_adj = build_grid_adj(rows, cols, torus);
    uint64_t* d_adj = nullptr;
    uint32_t* d_mcw = nullptr;
    uint32_t* d_nat = nullptr;
    CHECK_CUDA(cudaMalloc(&d_adj, sizeof(uint64_t) * n));
    CHECK_CUDA(cudaMalloc(&d_mcw, sizeof(uint32_t) * n_trials));
    CHECK_CUDA(cudaMalloc(&d_nat, sizeof(uint32_t) * n_trials));
    CHECK_CUDA(cudaMemcpy(d_adj, h_adj.data(), sizeof(uint64_t) * n, cudaMemcpyHostToDevice));

    cudaEvent_t ev0, ev1;
    CHECK_CUDA(cudaEventCreate(&ev0));
    CHECK_CUDA(cudaEventCreate(&ev1));
    int threads = 128;
    int blocks = (n_trials + threads - 1) / threads;
    CHECK_CUDA(cudaEventRecord(ev0));
    sweep_cutwidth_kernel<<<blocks, threads>>>(n, n_trials, d_adj, d_mcw, d_nat);
    CHECK_CUDA(cudaEventRecord(ev1));
    CHECK_CUDA(cudaEventSynchronize(ev1));
    float ms = 0.0f;
    CHECK_CUDA(cudaEventElapsedTime(&ms, ev0, ev1));

    std::vector<uint32_t> h_mcw(n_trials), h_nat(n_trials);
    CHECK_CUDA(cudaMemcpy(h_mcw.data(), d_mcw, sizeof(uint32_t) * n_trials, cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(h_nat.data(), d_nat, sizeof(uint32_t) * n_trials, cudaMemcpyDeviceToHost));

    uint32_t mcw_min = 999999, mcw_max = 0;
    uint32_t nat_min = 999999, nat_max = 0;
    uint64_t mcw_sum = 0, nat_sum = 0;
    int strict_wins = 0, ties = 0;
    for (int i = 0; i < n_trials; ++i) {
        if (h_mcw[i] < mcw_min) mcw_min = h_mcw[i];
        if (h_mcw[i] > mcw_max) mcw_max = h_mcw[i];
        if (h_nat[i] < nat_min) nat_min = h_nat[i];
        if (h_nat[i] > nat_max) nat_max = h_nat[i];
        mcw_sum += h_mcw[i];
        nat_sum += h_nat[i];
        if (h_mcw[i] < h_nat[i]) ++strict_wins;
        else if (h_mcw[i] == h_nat[i]) ++ties;
    }
    int ms_int = (int)(ms * 1000.0f + 0.5f); // integer microseconds for receipt display only
    printf("{\"name\":\"%s\",\"n_vars\":%d,\"trials\":%d,\"mcw_min\":%u,\"mcw_max\":%u,\"mcw_sum\":%llu,\"nat_min\":%u,\"nat_max\":%u,\"nat_sum\":%llu,\"mcw_strict_wins\":%d,\"ties\":%d,\"kernel_us\":%d}\n",
        name, n, n_trials, mcw_min, mcw_max, (unsigned long long)mcw_sum,
        nat_min, nat_max, (unsigned long long)nat_sum, strict_wins, ties, ms_int);

    CHECK_CUDA(cudaEventDestroy(ev0));
    CHECK_CUDA(cudaEventDestroy(ev1));
    CHECK_CUDA(cudaFree(d_adj));
    CHECK_CUDA(cudaFree(d_mcw));
    CHECK_CUDA(cudaFree(d_nat));
}

int main() {
    const int n_trials = 1024;
    run_topology("grid_5x5", 5, 5, false, n_trials);
    run_topology("torus_5x5", 5, 5, true, n_trials);
    run_topology("grid_6x6", 6, 6, false, n_trials);
    run_topology("torus_6x6", 6, 6, true, n_trials);
    return 0;
}
