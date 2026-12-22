// SHADOWS-SPACE-001 (WP 6.182) — Auto-Ordered DIMACS `.cnf` Sparse-CSR 16-Prime GPU RNS Solver
// Pure uint32_t CSR + uint64_t / __uint128_t (ZERO floats!) on RTX 5070 Laptop GPU.
// Reads ANY DIMACS `.cnf` file, runs deterministic min_cut_width variable ordering on the
// interaction graph, and evaluates exact multi-prime RNS WMC via frontier DP on GPU!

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

__global__ void csr_add_w_kernel(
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
    uint32_t b = row_ptr[dst], e = row_ptr[dst + 1];
    uint64_t acc = 0ULL;
    for (uint32_t i = b; i < e; ++i) {
        acc += dp_in[col_idx[i]];
        if (acc >= mod) acc -= mod;
    }
    dp_out[dst] = ((__uint128_t)acc * factor_w[dst]) % mod;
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
        while (iss >> lit && lit != 0) {
            cl.push_back({(lit > 0 ? lit : -lit) - 1, lit > 0});
        }
        if (!cl.empty()) cls.push_back(cl);
    }
    return has_header;
}

// Deterministic greedy min_cut_width ordering on the CNF primal interaction graph
static std::vector<int> min_cut_width_order(int n, const std::vector<std::vector<Lit>>& cls) {
    std::vector<std::vector<int>> adj(n);
    for (const auto& cl : cls) {
        for (size_t i = 0; i < cl.size(); ++i)
            for (size_t j = i + 1; j < cl.size(); ++j) {
                int u = cl[i].v, v = cl[j].v;
                if (u != v) {
                    adj[u].push_back(v);
                    adj[v].push_back(u);
                }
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
    if (!load_dimacs(argv[1], n, cls)) {
        fprintf(stderr, "MALFORMED_DIMACS: %s\n", argv[1]);
        return 2;
    }
    auto order = min_cut_width_order(n, cls);
    std::vector<int> pos_of(n, 0);
    for (int i = 0; i < n; ++i) pos_of[order[i]] = i;

    // Remap clauses to elimination index space 0..n-1 and compute realized bandwidth w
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
    if (max_w > 12) {
        fprintf(stderr, "BANDWIDTH_TOO_WIDE: w=%d > 12\n", max_w);
        return 3;
    }

    const uint32_t PRIMES4[4] = {2, 3, 5, 7};
    const uint64_t MOD16[16] = {
        2147483647ULL, 2147483629ULL, 2147483587ULL, 2147483579ULL,
        2147483563ULL, 2147483549ULL, 2147483543ULL, 2147483497ULL,
        2147483489ULL, 2147483477ULL, 2147483423ULL, 2147483399ULL,
        2147483353ULL, 2147483323ULL, 2147483269ULL, 2147483249ULL
    };
    int w = max_w;
    int n_states = 1 << w;
    uint64_t *d_in = nullptr, *d_out = nullptr, *d_fw = nullptr;
    uint32_t *d_rp = nullptr, *d_ci = nullptr;
    CHECK_CUDA(cudaMalloc(&d_in, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_out, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_fw, sizeof(uint64_t) * n_states));
    CHECK_CUDA(cudaMalloc(&d_rp, sizeof(uint32_t) * (n_states + 1)));
    CHECK_CUDA(cudaMalloc(&d_ci, sizeof(uint32_t) * (2 * n_states)));

    printf("{\"path\":\"%s\",\"n_vars\":%d,\"n_clauses\":%zu,\"auto_band_w\":%d,\"n_states\":%d,\"moduli\":[",
        argv[1], n, cls.size(), w, n_states);
    for (int k = 0; k < 16; ++k) printf("%s%llu", k ? "," : "", (unsigned long long)MOD16[k]);
    printf("],\"residues\":[");

    int threads = 128, blocks = (n_states + threads - 1) / threads;
    for (int k = 0; k < 16; ++k) {
        uint64_t mod = MOD16[k];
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
                    wt = ((__uint128_t)wt * f) % mod;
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
            csr_add_w_kernel<<<blocks, threads>>>(n_states, d_rp, d_ci, d_fw, mod, d_in, d_out);
            std::swap(d_in, d_out);
        }
        std::vector<uint64_t> h_res(n_states, 0ULL);
        CHECK_CUDA(cudaMemcpy(h_res.data(), d_in, sizeof(uint64_t) * n_states, cudaMemcpyDeviceToHost));
        uint64_t tot = 0ULL;
        for (int s = 0; s < n_states; ++s) {
            tot += h_res[s];
            if (tot >= mod) tot -= mod;
        }
        printf("%s%llu", k ? "," : "", (unsigned long long)tot);
    }
    printf("]}\n");

    CHECK_CUDA(cudaFree(d_in)); CHECK_CUDA(cudaFree(d_out)); CHECK_CUDA(cudaFree(d_fw));
    CHECK_CUDA(cudaFree(d_rp)); CHECK_CUDA(cudaFree(d_ci));
    return 0;
}
