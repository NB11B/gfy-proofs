// SHADOWS-SPACE-001 (WP 6.166) — 16-Prime (~496-bit) Sparse CSR GPU RNS Transfer-Matrix WMC
// Pure uint32_t CSR + uint64_t / __uint128_t (ZERO floats!) on RTX 5070 Laptop GPU.
// Covers:
//   - unsat_band3sat_n12_w6  (negative control: exact 0 across all 16 primes!)
//   - band3sat_n64_w8        (n=64,  2^64  assignments,  256 states)
//   - band3sat_n64_w10       (n=64,  2^64  assignments, 1024 states)
//   - band3sat_n128_w8       (n=128, 2^128 assignments,  256 states)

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

__global__ void csr_tm_step16(
    int n_states,
    const uint32_t* __restrict__ row_ptr,
    const uint32_t* __restrict__ col_idx,
    const uint64_t* __restrict__ factor_w,
    uint64_t mod,
    const uint64_t* __restrict__ dp_in,
    uint64_t* __restrict__ dp_out
) {
    int dst = blockIdx.x * blockDim.x + threadIdx.x;
    if (dst >= n_states) return;
    uint32_t beg = row_ptr[dst];
    uint32_t end = row_ptr[dst + 1];
    uint64_t acc = 0ULL;
    for (uint32_t e = beg; e < end; ++e) {
        acc += dp_in[col_idx[e]];
        if (acc >= mod) acc -= mod;
    }
    dp_out[dst] = ((__uint128_t)acc * factor_w[dst]) % mod;
}

struct Clause3 {
    int v[3];
    bool pos[3];
};

static bool eval_clause(const Clause3& cl, int step, int w, uint32_t win_mask) {
    for (int j = 0; j < 3; ++j) {
        int off = step - cl.v[j];
        bool bit = (win_mask >> (w - off)) & 1u;
        if (bit == cl.pos[j]) return true;
    }
    return false;
}

static std::vector<Clause3> make_band3sat(int n, int w, uint64_t seed) {
    std::vector<Clause3> cls;
    uint64_t st = seed;
    auto nxt = [&]() -> uint64_t {
        st = st * 6364136223846793005ULL + 1442695040888963407ULL;
        return st;
    };
    for (int step = w; step < n; ++step) {
        for (int c = 0; c < 2; ++c) {
            Clause3 cl;
            cl.v[0] = step;
            int o1 = 1 + (int)((nxt() >> 32) % (uint64_t)w);
            int o2 = 1 + (int)((nxt() >> 32) % (uint64_t)w);
            if (o2 == o1) o2 = (o1 % w) + 1;
            cl.v[1] = step - o1;
            cl.v[2] = step - o2;
            for (int j = 0; j < 3; ++j) cl.pos[j] = ((nxt() >> 40) & 1ULL) != 0ULL;
            cls.push_back(cl);
        }
    }
    return cls;
}

static std::vector<Clause3> make_unsat_band3sat() {
    // All 8 sign combinations over (w, w-1, w-2) at step = w -> guaranteed UNSAT!
    std::vector<Clause3> cls;
    int w = 6;
    for (int mask = 0; mask < 8; ++mask) {
        Clause3 cl;
        cl.v[0] = w;     cl.pos[0] = (mask & 1) != 0;
        cl.v[1] = w - 1; cl.pos[1] = (mask & 2) != 0;
        cl.v[2] = w - 2; cl.pos[2] = (mask & 4) != 0;
        cls.push_back(cl);
    }
    return cls;
}

static void run_case(const char* name, int n, int w, const std::vector<Clause3>& cls) {
    const uint32_t PRIMES4[4] = {2, 3, 5, 7};
    const uint64_t MOD16[16] = {
        2147483647ULL, 2147483629ULL, 2147483587ULL, 2147483579ULL,
        2147483563ULL, 2147483549ULL, 2147483543ULL, 2147483497ULL,
        2147483489ULL, 2147483477ULL, 2147483423ULL, 2147483399ULL,
        2147483353ULL, 2147483323ULL, 2147483269ULL, 2147483249ULL
    };
    int n_states = 1 << w;
    std::vector<std::vector<Clause3>> by_step(n);
    for (const auto& cl : cls) {
        int mv = cl.v[0];
        if (cl.v[1] > mv) mv = cl.v[1];
        if (cl.v[2] > mv) mv = cl.v[2];
        by_step[mv].push_back(cl);
    }

    uint64_t *d_in = nullptr, *d_out = nullptr, *d_fw = nullptr;
    uint32_t *d_rp = nullptr, *d_ci = nullptr;
    CHECK_CUDA(cudaMalloc(&d_in, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_out, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_fw, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_rp, sizeof(uint32_t) * (n_states + 1)));
    CHECK_CUDA(cudaMalloc(&d_ci, sizeof(uint32_t) * (2 * n_states)));

    printf("{\"name\":\"%s\",\"n_vars\":%d,\"band_w\":%d,\"n_clauses\":%zu,\"n_states\":%d,\"moduli\":[",
        name, n, w, cls.size(), n_states);
    for (int k = 0; k < 16; ++k) printf("%s%llu", k ? "," : "", (unsigned long long)MOD16[k]);
    printf("],\"residues\":[");

    int threads = 128, blocks = (n_states + threads - 1) / threads;
    for (int k = 0; k < 16; ++k) {
        uint64_t mod = MOD16[k];
        std::vector<uint64_t> h_init(n_states, 0ULL);
        for (int s = 0; s < n_states; ++s) {
            uint64_t wt = 1ULL;
            for (int i = 0; i < w; ++i) {
                uint32_t p = PRIMES4[i & 3];
                uint64_t f = ((s >> (w - 1 - i)) & 1) ? 1ULL : (uint64_t)(p - 1u);
                wt = ((__uint128_t)wt * f) % mod;
            }
            h_init[s] = wt;
        }
        CHECK_CUDA(cudaMemcpy(d_in, h_init.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));

        for (int step = w; step < n; ++step) {
            uint32_t p = PRIMES4[step & 3];
            std::vector<uint32_t> h_rp(n_states + 1, 0u), h_ci;
            std::vector<uint64_t> h_fw(n_states, 0ULL);
            h_ci.reserve(2 * n_states);
            for (int dst = 0; dst < n_states; ++dst) {
                h_rp[dst] = (uint32_t)h_ci.size();
                h_fw[dst] = (dst & 1) ? 1ULL : (uint64_t)(p - 1u);
                for (int old_bit = 0; old_bit <= 1; ++old_bit) {
                    uint32_t prev = ((uint32_t)old_bit << (w - 1)) | ((uint32_t)dst >> 1);
                    uint32_t win = ((uint32_t)old_bit << w) | (uint32_t)dst;
                    bool ok = true;
                    for (const auto& cl : by_step[step]) {
                        if (!eval_clause(cl, step, w, win)) { ok = false; break; }
                    }
                    if (ok) h_ci.push_back(prev);
                }
            }
            h_rp[n_states] = (uint32_t)h_ci.size();
            CHECK_CUDA(cudaMemcpy(d_rp, h_rp.data(), sizeof(uint32_t) * (n_states + 1), cudaMemcpyHostToDevice));
            if (!h_ci.empty())
                CHECK_CUDA(cudaMemcpy(d_ci, h_ci.data(), sizeof(uint32_t) * h_ci.size(), cudaMemcpyHostToDevice));
            CHECK_CUDA(cudaMemcpy(d_fw, h_fw.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));
            csr_tm_step16<<<blocks, threads>>>(n_states, d_rp, d_ci, d_fw, mod, d_in, d_out);
            std::swap(d_in, d_out);
        }

        std::vector<uint64_t> h_res(n_states, 0ULL);
        CHECK_CUDA(cudaMemcpy(h_res.data(), d_in, sizeof(uint64_t) * n_states, cudaMemcpyDeviceToHost));
        uint64_t total = 0ULL;
        for (int s = 0; s < n_states; ++s) {
            total += h_res[s];
            if (total >= mod) total -= mod;
        }
        printf("%s%llu", k ? "," : "", (unsigned long long)total);
    }
    printf("]}\n");

    CHECK_CUDA(cudaFree(d_in));
    CHECK_CUDA(cudaFree(d_out));
    CHECK_CUDA(cudaFree(d_fw));
    CHECK_CUDA(cudaFree(d_rp));
    CHECK_CUDA(cudaFree(d_ci));
}

int main() {
    run_case("unsat_band3sat_n12_w6", 12, 6, make_unsat_band3sat());
    run_case("band3sat_n64_w8", 64, 8, make_band3sat(64, 8, 0x9E3779B97F4A7C15ULL));
    run_case("band3sat_n64_w10", 64, 10, make_band3sat(64, 10, 0x517CC1B727220A95ULL));
    run_case("band3sat_n128_w8", 128, 8, make_band3sat(128, 8, 0xD1B54A32D192ED03ULL));
    return 0;
}
