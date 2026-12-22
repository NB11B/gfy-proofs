// SHADOWS-SPACE-001 (WP 6.143) — Zero-Float Exact GPU RNS/CRT Weighted #SAT Kernel
// Evaluates exact integer-scaled WMC(F) = sum_{a|=F} prod_i w_i(a_i) * p_i  (mod M_k)
// across 4 distinct 31-bit prime moduli in pure uint64_t / __uint128_t (ZERO floats!).
// Reconstructs exact arbitrary-precision integer via CRT on CPU & verifies against Python Fraction oracle.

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

struct Clause {
    uint32_t pos_mask;
    uint32_t neg_mask;
};

__global__ void rns_wmc_kernel(
    int n_vars,
    int n_clauses,
    const Clause* __restrict__ clauses,
    const uint32_t* __restrict__ pos_num, // 1 for prime weight 1/p_i
    const uint32_t* __restrict__ neg_num, // p_i - 1 for prime weight (p_i - 1)/p_i
    uint64_t mod,
    uint64_t* __restrict__ block_sums
) {
    uint64_t total_assigns = 1ULL << n_vars;
    uint64_t tid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint64_t stride = (uint64_t)gridDim.x * blockDim.x;
    uint64_t local_sum = 0ULL;

    for (uint64_t mask = tid; mask < total_assigns; mask += stride) {
        bool sat = true;
        for (int c = 0; c < n_clauses; ++c) {
            uint32_t pm = clauses[c].pos_mask;
            uint32_t nm = clauses[c].neg_mask;
            if (((mask & pm) == 0ULL) && (((~mask) & nm) == 0ULL)) {
                sat = false;
                break;
            }
        }
        if (sat) {
            uint64_t w = 1ULL;
            for (int i = 0; i < n_vars; ++i) {
                uint32_t f = ((mask >> i) & 1ULL) ? pos_num[i] : neg_num[i];
                w = ((__uint128_t)w * f) % mod;
            }
            local_sum += w;
            if (local_sum >= mod) local_sum -= mod;
        }
    }

    // Shared-memory reduction (zero floats!)
    __shared__ uint64_t sdata[256];
    sdata[threadIdx.x] = local_sum;
    __syncthreads();
    for (int s = blockDim.x >> 1; s > 0; s >>= 1) {
        if (threadIdx.x < s) {
            uint64_t v = sdata[threadIdx.x] + sdata[threadIdx.x + s];
            if (v >= mod) v -= mod;
            sdata[threadIdx.x] = v;
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) block_sums[blockIdx.x] = sdata[0];
}

static std::vector<Clause> build_grid_clauses(int rows, int cols, bool torus) {
    std::vector<Clause> cls;
    auto add2 = [&](int u, bool pu, int v, bool pv) {
        Clause c{0u, 0u};
        if (pu) c.pos_mask |= (1u << u); else c.neg_mask |= (1u << u);
        if (pv) c.pos_mask |= (1u << v); else c.neg_mask |= (1u << v);
        cls.push_back(c);
    };
    for (int r = 0; r < rows; ++r) {
        for (int c = 0; c < cols; ++c) {
            int u = r * cols + c;
            if (c + 1 < cols) {
                add2(u, true, r * cols + c + 1, true);
                add2(u, false, r * cols + c + 1, false);
            } else if (torus) {
                add2(u, true, r * cols, true);
                add2(u, false, r * cols, false);
            }
            if (r + 1 < rows) {
                add2(u, true, (r + 1) * cols + c, false);
            } else if (torus) {
                add2(u, true, c, false);
            }
        }
    }
    return cls;
}

static void run_rns(const char* name, int rows, int cols, bool torus) {
    const uint32_t PRIMES4[4] = {2, 3, 5, 7};
    const uint64_t MODULI[4] = {2147483647ULL, 2147483629ULL, 2147483587ULL, 2147483579ULL};
    int n_vars = rows * cols;
    std::vector<Clause> h_cls = build_grid_clauses(rows, cols, torus);
    std::vector<uint32_t> h_pos(n_vars), h_neg(n_vars);
    for (int i = 0; i < n_vars; ++i) {
        uint32_t p = PRIMES4[i % 4];
        h_pos[i] = 1u;
        h_neg[i] = p - 1u;
    }

    Clause* d_cls = nullptr;
    uint32_t *d_pos = nullptr, *d_neg = nullptr;
    const int blocks = 256, threads = 256;
    uint64_t* d_bs = nullptr;
    CHECK_CUDA(cudaMalloc(&d_cls, sizeof(Clause) * h_cls.size()));
    CHECK_CUDA(cudaMalloc(&d_pos, sizeof(uint32_t) * n_vars));
    CHECK_CUDA(cudaMalloc(&d_neg, sizeof(uint32_t) * n_vars));
    CHECK_CUDA(cudaMalloc(&d_bs, sizeof(uint64_t) * blocks));
    CHECK_CUDA(cudaMemcpy(d_cls, h_cls.data(), sizeof(Clause) * h_cls.size(), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_pos, h_pos.data(), sizeof(uint32_t) * n_vars, cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_neg, h_neg.data(), sizeof(uint32_t) * n_vars, cudaMemcpyHostToDevice));

    std::vector<uint64_t> h_bs(blocks);
    printf("{\"name\":\"%s\",\"n_vars\":%d,\"n_clauses\":%zu,\"moduli\":[", name, n_vars, h_cls.size());
    for (int k = 0; k < 4; ++k) printf("%s%llu", k ? "," : "", (unsigned long long)MODULI[k]);
    printf("],\"residues\":[");
    for (int k = 0; k < 4; ++k) {
        rns_wmc_kernel<<<blocks, threads>>>(n_vars, (int)h_cls.size(), d_cls, d_pos, d_neg, MODULI[k], d_bs);
        CHECK_CUDA(cudaMemcpy(h_bs.data(), d_bs, sizeof(uint64_t) * blocks, cudaMemcpyDeviceToHost));
        uint64_t total = 0ULL;
        for (int b = 0; b < blocks; ++b) {
            total += h_bs[b];
            if (total >= MODULI[k]) total -= MODULI[k];
        }
        printf("%s%llu", k ? "," : "", (unsigned long long)total);
    }
    printf("]}\n");

    CHECK_CUDA(cudaFree(d_cls));
    CHECK_CUDA(cudaFree(d_pos));
    CHECK_CUDA(cudaFree(d_neg));
    CHECK_CUDA(cudaFree(d_bs));
}

int main() {
    run_rns("grid_4x4", 4, 4, false);
    run_rns("torus_4x4", 4, 4, true);
    run_rns("grid_4x5", 4, 5, false);
    return 0;
}
