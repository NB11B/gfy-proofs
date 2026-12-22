// SHADOWS-SPACE-001 (WP 6.189) — Authentic C' 32-Prime (~992-bit) Auto-Ordered DIMACS GPU Solver
// Mirrors DTBRCore Lean 4 invariants directly on device (zero floats, zero cuRAND):
//   1. Support-pruned / zero-skip transition semantics (`fold_zero_skip_mod` / `TailZero`):
//      states with zero surviving predecessors or zero accumulated mass skip the 128-bit mul entirely.
//   2. Identity-weight bypass (`runPruned_eq_runFull`):
//      states with factor_w == 1 bypass `__uint128_t` multiplication directly.
//   3. On-device conservation / residue-range guard:
//      any residue >= mod or overflow sets `d_fail_flag = 1` loudly on device.

#include <cuda_runtime.h>
#include <algorithm>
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

struct CPrimeCounters {
    unsigned long long zero_skips;
    unsigned long long id_skips;
    unsigned long long mul_ops;
    unsigned int fail_flag;
};

__global__ void csr_cprime_kernel32(
    int n_states,
    const uint32_t* __restrict__ row_ptr,
    const uint32_t* __restrict__ col_idx,
    const uint64_t* __restrict__ factor_w,
    uint64_t mod,
    const uint64_t* __restrict__ dp_in,
    uint64_t* __restrict__ dp_out,
    CPrimeCounters* __restrict__ ctr
) {
    int dst = blockIdx.x * blockDim.x + threadIdx.x;
    if (dst >= n_states) return;

    uint32_t b = row_ptr[dst], e = row_ptr[dst + 1];
    // TailZero / empty-support bypass: no surviving predecessors -> exact zero, skip mul
    if (b == e) {
        dp_out[dst] = 0ULL;
        atomicAdd(&ctr->zero_skips, 1ULL);
        return;
    }

    uint64_t acc = 0ULL;
    for (uint32_t i = b; i < e; ++i) {
        uint64_t v = dp_in[col_idx[i]];
        if (v >= mod) {
            atomicOr(&ctr->fail_flag, 1u);
            return;
        }
        if (v == 0ULL) continue; // zero-skip accumulation (fold_zero_skip_mod)
        acc += v;
        if (acc >= mod) acc -= mod;
    }

    // Zero-mass bypass: exact zero after active sum -> skip 128-bit modular mul
    if (acc == 0ULL) {
        dp_out[dst] = 0ULL;
        atomicAdd(&ctr->zero_skips, 1ULL);
        return;
    }

    uint64_t fw = factor_w[dst];
    if (fw >= mod) {
        atomicOr(&ctr->fail_flag, 2u);
        return;
    }
    // Identity-weight bypass (`runPruned_eq_runFull`): factor_w == 1 -> no mul needed
    if (fw == 1ULL) {
        dp_out[dst] = acc;
        atomicAdd(&ctr->id_skips, 1ULL);
        return;
    }

    uint64_t out = (uint64_t)(((__uint128_t)acc * fw) % mod);
    if (out >= mod) {
        atomicOr(&ctr->fail_flag, 4u);
        return;
    }
    dp_out[dst] = out;
    atomicAdd(&ctr->mul_ops, 1ULL);
}

struct Lit { int v; bool pos; };

static bool load_dimacs(const char* path, int& n_vars, std::vector<std::vector<Lit>>& cls) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    n_vars = 0;
    bool has_header = false;
    cls.clear();
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == 'c' || line[0] == '%' || line[0] == '0') continue;
        if (line[0] == 'p') {
            std::istringstream iss(line);
            std::string p, fmt; int n_cl = 0;
            iss >> p >> fmt >> n_vars >> n_cl;
            has_header = (fmt == "cnf" && n_vars > 0);
            continue;
        }
        std::istringstream iss(line);
        int lit = 0;
        std::vector<Lit> cl;
        while (iss >> lit && lit != 0) cl.push_back({(lit > 0 ? lit : -lit) - 1, lit > 0});
        if (!cl.empty()) cls.push_back(cl);
    }
    return has_header;
}

static std::vector<int> min_cut_width_order(int n, const std::vector<std::vector<Lit>>& cls) {
    std::vector<std::vector<int>> adj(n);
    for (const auto& cl : cls) {
        for (size_t i = 0; i < cl.size(); ++i)
            for (size_t j = i + 1; j < cl.size(); ++j) {
                int u = cl[i].v, v = cl[j].v;
                if (u != v) { adj[u].push_back(v); adj[v].push_back(u); }
            }
    }
    for (int i = 0; i < n; ++i) {
        std::sort(adj[i].begin(), adj[i].end());
        adj[i].erase(std::unique(adj[i].begin(), adj[i].end()), adj[i].end());
    }
    std::vector<uint8_t> chosen(n, 0);
    std::vector<int> order;
    order.reserve(n);
    for (int step = 0; step < n; ++step) {
        int best_v = -1, best_f = 1000000, best_deg = 1000000;
        for (int v = 0; v < n; ++v) {
            if (chosen[v]) continue;
            chosen[v] = 1;
            int f = 0;
            for (int u = 0; u < n; ++u) {
                if (!chosen[u]) continue;
                for (int w : adj[u]) if (!chosen[w]) { ++f; break; }
            }
            int deg = 0;
            for (int w : adj[v]) if (!chosen[w]) ++deg;
            chosen[v] = 0;
            if (f < best_f || (f == best_f && (deg < best_deg || (deg == best_deg && v < best_v)))) {
                best_f = f; best_deg = deg; best_v = v;
            }
        }
        chosen[best_v] = 1;
        order.push_back(best_v);
    }
    return order;
}

int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <file.cnf>\n", argv[0]); return 1; }
    int n = 0;
    std::vector<std::vector<Lit>> cls;
    if (!load_dimacs(argv[1], n, cls)) { fprintf(stderr, "MALFORMED_DIMACS: %s\n", argv[1]); return 2; }
    auto order = min_cut_width_order(n, cls);
    std::vector<int> pos_of(n, 0);
    for (int i = 0; i < n; ++i) pos_of[order[i]] = i;

    int max_w = 1;
    std::vector<std::vector<std::vector<Lit>>> by_step(n);
    for (const auto& cl : cls) {
        std::vector<Lit> r;
        int mn = n, mx = -1;
        for (const auto& l : cl) {
            int p = pos_of[l.v];
            r.push_back({p, l.pos});
            if (p < mn) mn = p;
            if (p > mx) mx = p;
        }
        if (mx - mn > max_w) max_w = mx - mn;
        by_step[mx].push_back(r);
    }
    if (max_w > 12) { fprintf(stderr, "BANDWIDTH_TOO_WIDE: w=%d > 12\n", max_w); return 3; }

    const uint32_t PRIMES4[4] = {2, 3, 5, 7};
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
    int w = max_w, n_states = 1 << w;
    uint64_t *d_in = nullptr, *d_out = nullptr, *d_fw = nullptr;
    uint32_t *d_rp = nullptr, *d_ci = nullptr;
    CPrimeCounters *d_ctr = nullptr;
    CHECK_CUDA(cudaMalloc(&d_in, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_out, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_fw, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_rp, sizeof(uint32_t) * (n_states + 1)));
    CHECK_CUDA(cudaMalloc(&d_ci, sizeof(uint32_t) * (2 * n_states)));
    CHECK_CUDA(cudaMalloc(&d_ctr, sizeof(CPrimeCounters)));

    CPrimeCounters h_ctr{0ULL, 0ULL, 0ULL, 0u};
    CHECK_CUDA(cudaMemcpy(d_ctr, &h_ctr, sizeof(CPrimeCounters), cudaMemcpyHostToDevice));

    std::vector<uint64_t> residues(32, 0ULL);
    int threads = 128, blocks = (n_states + threads - 1) / threads;
    for (int k = 0; k < 32; ++k) {
        uint64_t mod = MOD32[k];
        std::vector<uint64_t> h_init(n_states, 0ULL);
        for (int s = 0; s < n_states; ++s) {
            bool ok = true;
            for (int step = 0; step < std::min(w, n); ++step) {
                for (const auto& cl : by_step[step]) {
                    bool sat = false;
                    for (const auto& l : cl) {
                        bool bit = (s >> (w - 1 - l.v)) & 1;
                        if (bit == l.pos) { sat = true; break; }
                    }
                    if (!sat) { ok = false; break; }
                }
                if (!ok) break;
            }
            if (ok) {
                uint64_t wt = 1ULL;
                for (int i = 0; i < std::min(w, n); ++i) {
                    uint32_t p = PRIMES4[order[i] & 3];
                    uint64_t f = ((s >> (w - 1 - i)) & 1) ? 1ULL : (uint64_t)(p - 1u);
                    if (f != 1ULL) wt = ((__uint128_t)wt * f) % mod;
                }
                h_init[s] = wt;
            }
        }
        CHECK_CUDA(cudaMemcpy(d_in, h_init.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));
        for (int step = w; step < n; ++step) {
            uint32_t p = PRIMES4[order[step] & 3];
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
                        bool sat = false;
                        for (const auto& l : cl) {
                            int off = step - l.v;
                            bool bit = (win >> off) & 1u;
                            if (bit == l.pos) { sat = true; break; }
                        }
                        if (!sat) { ok = false; break; }
                    }
                    if (ok) h_ci.push_back(prev);
                }
            }
            h_rp[n_states] = (uint32_t)h_ci.size();
            CHECK_CUDA(cudaMemcpy(d_rp, h_rp.data(), sizeof(uint32_t) * (n_states + 1), cudaMemcpyHostToDevice));
            if (!h_ci.empty())
                CHECK_CUDA(cudaMemcpy(d_ci, h_ci.data(), sizeof(uint32_t) * h_ci.size(), cudaMemcpyHostToDevice));
            CHECK_CUDA(cudaMemcpy(d_fw, h_fw.data(), sizeof(uint64_t) * n_states, cudaMemcpyHostToDevice));
            csr_cprime_kernel32<<<blocks, threads>>>(n_states, d_rp, d_ci, d_fw, mod, d_in, d_out, d_ctr);
            std::swap(d_in, d_out);
        }
        std::vector<uint64_t> h_res(n_states, 0ULL);
        CHECK_CUDA(cudaMemcpy(h_res.data(), d_in, sizeof(uint64_t) * n_states, cudaMemcpyDeviceToHost));
        uint64_t tot = 0ULL;
        for (int s = 0; s < n_states; ++s) {
            tot += h_res[s];
            if (tot >= mod) tot -= mod;
        }
        residues[k] = tot;
    }

    CHECK_CUDA(cudaMemcpy(&h_ctr, d_ctr, sizeof(CPrimeCounters), cudaMemcpyDeviceToHost));
    printf("{\"path\":\"%s\",\"n_vars\":%d,\"n_clauses\":%zu,\"auto_band_w\":%d,\"n_states\":%d,"
           "\"cprime\":{\"zero_skips\":%llu,\"id_skips\":%llu,\"mul_ops\":%llu,\"fail_flag\":%u,\"conserved_ok\":%s},"
           "\"moduli\":[",
           argv[1], n, cls.size(), w, n_states,
           h_ctr.zero_skips, h_ctr.id_skips, h_ctr.mul_ops, h_ctr.fail_flag,
           h_ctr.fail_flag == 0u ? "true" : "false");
    for (int k = 0; k < 32; ++k) printf("%s%llu", k ? "," : "", (unsigned long long)MOD32[k]);
    printf("],\"residues\":[");
    for (int k = 0; k < 32; ++k) printf("%s%llu", k ? "," : "", (unsigned long long)residues[k]);
    printf("]}\n");

    CHECK_CUDA(cudaFree(d_in)); CHECK_CUDA(cudaFree(d_out)); CHECK_CUDA(cudaFree(d_fw));
    CHECK_CUDA(cudaFree(d_rp)); CHECK_CUDA(cudaFree(d_ci)); CHECK_CUDA(cudaFree(d_ctr));
    return h_ctr.fail_flag == 0u ? 0 : 4;
}
