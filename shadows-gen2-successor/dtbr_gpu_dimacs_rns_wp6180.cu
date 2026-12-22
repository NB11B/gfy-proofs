// SHADOWS-SPACE-001 (WP 6.180) — Direct External DIMACS `.cnf` Parser + 8-Prime GPU RNS WMC
// Pure uint32_t / uint64_t / __uint128_t (ZERO floats!) on RTX 5070 Laptop GPU.
// Reads real `.cnf` files directly from disk via CLI args!

#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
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

__global__ void dimacs_rns_kernel(
    int n_vars,
    int n_clauses,
    const Clause* __restrict__ clauses,
    const uint32_t* __restrict__ primes4,
    uint64_t mod,
    uint64_t* __restrict__ block_sums
) {
    uint64_t total = 1ULL << n_vars;
    uint64_t tid = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint64_t stride = (uint64_t)gridDim.x * blockDim.x;
    uint64_t acc = 0ULL;

    for (uint64_t mask = tid; mask < total; mask += stride) {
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
                uint32_t p = primes4[i & 3];
                uint64_t f = ((mask >> i) & 1ULL) ? 1ULL : (uint64_t)(p - 1u);
                w = ((__uint128_t)w * f) % mod;
            }
            acc += w;
            if (acc >= mod) acc -= mod;
        }
    }

    __shared__ uint64_t sdata[256];
    sdata[threadIdx.x] = acc;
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

static bool load_dimacs(const char* path, int& n_vars, std::vector<Clause>& cls) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    n_vars = 0;
    cls.clear();
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == 'c' || line[0] == '%' || line[0] == '0') continue;
        if (line[0] == 'p') {
            std::istringstream iss(line);
            std::string p, fmt;
            int n_cl = 0;
            iss >> p >> fmt >> n_vars >> n_cl;
            continue;
        }
        std::istringstream iss(line);
        int lit = 0;
        Clause cl{0u, 0u};
        bool any = false;
        while (iss >> lit && lit != 0) {
            int v = (lit > 0 ? lit : -lit) - 1;
            if (lit > 0) cl.pos_mask |= (1u << v);
            else cl.neg_mask |= (1u << v);
            any = true;
        }
        if (any) cls.push_back(cl);
    }
    return n_vars > 0;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <file1.cnf> [file2.cnf ...]\n", argv[0]);
        return 1;
    }
    const uint32_t h_p4[4] = {2, 3, 5, 7};
    const uint64_t MOD8[8] = {
        2147483647ULL, 2147483629ULL, 2147483587ULL, 2147483579ULL,
        2147483563ULL, 2147483549ULL, 2147483543ULL, 2147483497ULL
    };
    uint32_t* d_p4 = nullptr;
    CHECK_CUDA(cudaMalloc(&d_p4, sizeof(uint32_t) * 4));
    CHECK_CUDA(cudaMemcpy(d_p4, h_p4, sizeof(uint32_t) * 4, cudaMemcpyHostToDevice));
    const int blocks = 256, threads = 256;
    uint64_t* d_bs = nullptr;
    CHECK_CUDA(cudaMalloc(&d_bs, sizeof(uint64_t) * blocks));

    for (int i = 1; i < argc; ++i) {
        int n_vars = 0;
        std::vector<Clause> cls;
        if (!load_dimacs(argv[i], n_vars, cls)) {
            fprintf(stderr, "Failed to parse DIMACS: %s\n", argv[i]);
            return 2;
        }
        Clause* d_cls = nullptr;
        CHECK_CUDA(cudaMalloc(&d_cls, sizeof(Clause) * cls.size()));
        CHECK_CUDA(cudaMemcpy(d_cls, cls.data(), sizeof(Clause) * cls.size(), cudaMemcpyHostToDevice));
        printf("{\"path\":\"%s\",\"n_vars\":%d,\"n_clauses\":%zu,\"moduli\":[", argv[i], n_vars, cls.size());
        for (int k = 0; k < 8; ++k) printf("%s%llu", k ? "," : "", (unsigned long long)MOD8[k]);
        printf("],\"residues\":[");
        std::vector<uint64_t> h_bs(blocks);
        for (int k = 0; k < 8; ++k) {
            dimacs_rns_kernel<<<blocks, threads>>>(n_vars, (int)cls.size(), d_cls, d_p4, MOD8[k], d_bs);
            CHECK_CUDA(cudaMemcpy(h_bs.data(), d_bs, sizeof(uint64_t) * blocks, cudaMemcpyDeviceToHost));
            uint64_t tot = 0ULL;
            for (int b = 0; b < blocks; ++b) {
                tot += h_bs[b];
                if (tot >= MOD8[k]) tot -= MOD8[k];
            }
            printf("%s%llu", k ? "," : "", (unsigned long long)tot);
        }
        printf("]}\n");
        CHECK_CUDA(cudaFree(d_cls));
    }
    CHECK_CUDA(cudaFree(d_p4));
    CHECK_CUDA(cudaFree(d_bs));
    return 0;
}
