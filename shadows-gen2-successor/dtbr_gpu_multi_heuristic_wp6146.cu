// SHADOWS-SPACE-001 (WP 6.146) — Multi-Heuristic GPU Bitmask Sweep (12,288 trials!)
// Pure uint64_t bitmasks + __popcll ONLY (zero FP32, zero FP64, zero cuRAND).
// Compares min_cut_width vs min_fill vs min_degree vs shuffled natural across:
//   - torus_5x5  (n=25, 3,072 trials — checks mcw=9 fixed-point claim!)
//   - grid_7x7   (n=49, 3,072 trials)
//   - torus_7x7  (n=49, 3,072 trials)
//   - grid_4x4x4 (n=64, 3,072 trials — 3D cubic lattice using full 64-bit masks!)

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

__device__ __forceinline__ int popcount64(uint64_t x) {
    return __popcll(x);
}

__device__ __forceinline__ uint64_t mask_all(int n) {
    return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
}

__device__ __forceinline__ int vertex_frontier(const uint64_t* adj, uint64_t cand, uint64_t all_m) {
    uint64_t outside = all_m ^ cand;
    int f = 0;
    uint64_t cm = cand;
    while (cm) {
        int u = __ffsll(cm) - 1;
        cm &= (cm - 1ULL);
        if (adj[u] & outside) ++f;
    }
    return f;
}

__global__ void multi_heuristic_kernel(
    int n,
    int n_trials,
    const uint64_t* __restrict__ base_adj,
    uint32_t* __restrict__ out_mcw,
    uint32_t* __restrict__ out_nat,
    uint32_t* __restrict__ out_mindeg,
    uint32_t* __restrict__ out_minfill
) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= n_trials) return;

    uint8_t perm[64];
    for (int i = 0; i < n; ++i) perm[i] = (uint8_t)i;
    uint64_t state = 0xD1B54A32D192ED03ULL ^ ((uint64_t)(tid + 1) * 0x94D049BB133111EBULL);
    for (int i = n - 1; i > 0; --i) {
        state = state * 6364136223846793005ULL + 1442695040888963407ULL;
        int j = (int)((state >> 32) % (uint64_t)(i + 1));
        uint8_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }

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
    uint64_t all_m = mask_all(n);

    // 1. Natural (shuffled)
    uint64_t chosen = 0ULL;
    int mx_nat = 0;
    for (int i = 0; i < n; ++i) {
        chosen |= (1ULL << i);
        int f = vertex_frontier(adj, chosen, all_m);
        if (f > mx_nat) mx_nat = f;
    }
    out_nat[tid] = (uint32_t)mx_nat;

    // 2. Greedy min_cut_width
    chosen = 0ULL;
    uint64_t rem = all_m;
    int mx_mcw = 0;
    for (int step = 0; step < n; ++step) {
        int best_v = -1, best_f = 1000000, best_deg = 1000000;
        uint64_t rm = rem;
        while (rm) {
            int v = __ffsll(rm) - 1;
            rm &= (rm - 1ULL);
            int f = vertex_frontier(adj, chosen | (1ULL << v), all_m);
            int deg = popcount64(adj[v] & rem);
            if (f < best_f || (f == best_f && (deg < best_deg || (deg == best_deg && v < best_v)))) {
                best_f = f; best_deg = deg; best_v = v;
            }
        }
        chosen |= (1ULL << best_v);
        rem ^= (1ULL << best_v);
        if (best_f > mx_mcw) mx_mcw = best_f;
    }
    out_mcw[tid] = (uint32_t)mx_mcw;

    // 3. min_degree (measures frontier on original graph adj!)
    uint64_t dyn_adj[64];
    for (int i = 0; i < n; ++i) dyn_adj[i] = adj[i];
    chosen = 0ULL; rem = all_m;
    int mx_deg = 0;
    for (int step = 0; step < n; ++step) {
        int best_v = -1, best_deg = 1000000;
        uint64_t rm = rem;
        while (rm) {
            int v = __ffsll(rm) - 1;
            rm &= (rm - 1ULL);
            int deg = popcount64(dyn_adj[v] & rem);
            if (deg < best_deg || (deg == best_deg && v < best_v)) {
                best_deg = deg; best_v = v;
            }
        }
        uint64_t nbrs = dyn_adj[best_v] & rem;
        uint64_t nm = nbrs;
        while (nm) {
            int u = __ffsll(nm) - 1;
            nm &= (nm - 1ULL);
            dyn_adj[u] |= (nbrs & ~(1ULL << u));
        }
        chosen |= (1ULL << best_v);
        rem ^= (1ULL << best_v);
        int f = vertex_frontier(adj, chosen, all_m);
        if (f > mx_deg) mx_deg = f;
    }
    out_mindeg[tid] = (uint32_t)mx_deg;

    // 4. min_fill
    for (int i = 0; i < n; ++i) dyn_adj[i] = adj[i];
    chosen = 0ULL; rem = all_m;
    int mx_fill = 0;
    for (int step = 0; step < n; ++step) {
        int best_v = -1, best_fill = 1000000, best_deg = 1000000;
        uint64_t rm = rem;
        while (rm) {
            int v = __ffsll(rm) - 1;
            rm &= (rm - 1ULL);
            uint64_t nbrs = dyn_adj[v] & rem;
            int deg = popcount64(nbrs);
            int fill = 0;
            uint64_t nm = nbrs;
            while (nm) {
                int u = __ffsll(nm) - 1;
                nm &= (nm - 1ULL);
                fill += popcount64(nm & ~dyn_adj[u]);
            }
            if (fill < best_fill || (fill == best_fill && (deg < best_deg || (deg == best_deg && v < best_v)))) {
                best_fill = fill; best_deg = deg; best_v = v;
            }
        }
        uint64_t nbrs = dyn_adj[best_v] & rem;
        uint64_t nm = nbrs;
        while (nm) {
            int u = __ffsll(nm) - 1;
            nm &= (nm - 1ULL);
            dyn_adj[u] |= (nbrs & ~(1ULL << u));
        }
        chosen |= (1ULL << best_v);
        rem ^= (1ULL << best_v);
        int f = vertex_frontier(adj, chosen, all_m);
        if (f > mx_fill) mx_fill = f;
    }
    out_minfill[tid] = (uint32_t)mx_fill;
}

static std::vector<uint64_t> build_grid2d(int rows, int cols, bool torus) {
    int n = rows * cols;
    std::vector<uint64_t> adj(n, 0ULL);
    auto add_e = [&](int u, int v) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); };
    for (int r = 0; r < rows; ++r) {
        for (int c = 0; c < cols; ++c) {
            int u = r * cols + c;
            if (c + 1 < cols) add_e(u, r * cols + c + 1);
            else if (torus) add_e(u, r * cols);
            if (r + 1 < rows) add_e(u, (r + 1) * cols + c);
            else if (torus) add_e(u, c);
        }
    }
    return adj;
}

static std::vector<uint64_t> build_grid3d(int dx, int dy, int dz) {
    int n = dx * dy * dz;
    std::vector<uint64_t> adj(n, 0ULL);
    auto id = [&](int x, int y, int z) { return (x * dy + y) * dz + z; };
    auto add_e = [&](int u, int v) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); };
    for (int x = 0; x < dx; ++x)
        for (int y = 0; y < dy; ++y)
            for (int z = 0; z < dz; ++z) {
                int u = id(x, y, z);
                if (x + 1 < dx) add_e(u, id(x + 1, y, z));
                if (y + 1 < dy) add_e(u, id(x, y + 1, z));
                if (z + 1 < dz) add_e(u, id(x, y, z + 1));
            }
    return adj;
}

static void run_topo(const char* name, int n, const std::vector<uint64_t>& h_adj, int n_trials) {
    uint64_t* d_adj = nullptr;
    uint32_t *d_mcw = nullptr, *d_nat = nullptr, *d_deg = nullptr, *d_fill = nullptr;
    CHECK_CUDA(cudaMalloc(&d_adj, sizeof(uint64_t) * n));
    CHECK_CUDA(cudaMalloc(&d_mcw, sizeof(uint32_t) * n_trials));
    CHECK_CUDA(cudaMalloc(&d_nat, sizeof(uint32_t) * n_trials));
    CHECK_CUDA(cudaMalloc(&d_deg, sizeof(uint32_t) * n_trials));
    CHECK_CUDA(cudaMalloc(&d_fill, sizeof(uint32_t) * n_trials));
    CHECK_CUDA(cudaMemcpy(d_adj, h_adj.data(), sizeof(uint64_t) * n, cudaMemcpyHostToDevice));

    int threads = 128, blocks = (n_trials + threads - 1) / threads;
    multi_heuristic_kernel<<<blocks, threads>>>(n, n_trials, d_adj, d_mcw, d_nat, d_deg, d_fill);
    CHECK_CUDA(cudaDeviceSynchronize());

    std::vector<uint32_t> mcw(n_trials), nat(n_trials), deg(n_trials), fill(n_trials);
    CHECK_CUDA(cudaMemcpy(mcw.data(), d_mcw, sizeof(uint32_t) * n_trials, cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(nat.data(), d_nat, sizeof(uint32_t) * n_trials, cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(deg.data(), d_deg, sizeof(uint32_t) * n_trials, cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(fill.data(), d_fill, sizeof(uint32_t) * n_trials, cudaMemcpyDeviceToHost));

    uint32_t mcw_min = 999999, mcw_max = 0;
    uint64_t mcw_sum = 0, nat_sum = 0, deg_sum = 0, fill_sum = 0;
    int wins_vs_all = 0, ties_best = 0;
    for (int i = 0; i < n_trials; ++i) {
        if (mcw[i] < mcw_min) mcw_min = mcw[i];
        if (mcw[i] > mcw_max) mcw_max = mcw[i];
        mcw_sum += mcw[i]; nat_sum += nat[i]; deg_sum += deg[i]; fill_sum += fill[i];
        uint32_t best_other = nat[i];
        if (deg[i] < best_other) best_other = deg[i];
        if (fill[i] < best_other) best_other = fill[i];
        if (mcw[i] < best_other) ++wins_vs_all;
        else if (mcw[i] == best_other) ++ties_best;
    }
    printf("{\"name\":\"%s\",\"n_vars\":%d,\"trials\":%d,\"mcw_min\":%u,\"mcw_max\":%u,\"mcw_sum\":%llu,\"nat_sum\":%llu,\"deg_sum\":%llu,\"fill_sum\":%llu,\"mcw_strict_wins_vs_all\":%d,\"ties_best\":%d}\n",
        name, n, n_trials, mcw_min, mcw_max,
        (unsigned long long)mcw_sum, (unsigned long long)nat_sum,
        (unsigned long long)deg_sum, (unsigned long long)fill_sum,
        wins_vs_all, ties_best);

    CHECK_CUDA(cudaFree(d_adj));
    CHECK_CUDA(cudaFree(d_mcw));
    CHECK_CUDA(cudaFree(d_nat));
    CHECK_CUDA(cudaFree(d_deg));
    CHECK_CUDA(cudaFree(d_fill));
}

int main() {
    const int n_trials = 3072;
    run_topo("torus_5x5", 25, build_grid2d(5, 5, true), n_trials);
    run_topo("grid_7x7", 49, build_grid2d(7, 7, false), n_trials);
    run_topo("torus_7x7", 49, build_grid2d(7, 7, true), n_trials);
    run_topo("grid_4x4x4", 64, build_grid3d(4, 4, 4), n_trials);
    return 0;
}
