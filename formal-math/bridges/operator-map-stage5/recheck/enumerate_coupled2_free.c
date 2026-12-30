/*
 * Mechanical enumeration of 2-variable coupled rational systems (a', b')
 * over leaves {a, b, x, 1, 2} up to total size n = size(f_a) + size(f_b) <= 3
 * (and optionally 4), where ONLY a_m is required to converge (b_m may diverge,
 * e.g. as an internal counter!). Starting values: a0 in {0, 1, x}, b0 in {1, x}.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <omp.h>

#define P1 2305843009213693951ULL
#define P2 2305843009213693921ULL
#define INV2_P1 ((P1 + 1) / 2)
#define INV2_P2 ((P2 + 1) / 2)
#define REFUSED UINT64_MAX
#define GPTS 7

static inline uint64_t addm(uint64_t a, uint64_t b, uint64_t p) { uint64_t s = a + b; return s >= p ? s - p : s; }
static inline uint64_t subm(uint64_t a, uint64_t b, uint64_t p) { return a >= b ? a - b : a + p - b; }
static inline uint64_t mulm(uint64_t a, uint64_t b, uint64_t p) { return (uint64_t)(((__uint128_t)a * b) % p); }
static uint64_t powm(uint64_t a, uint64_t e, uint64_t p) {
    uint64_t r = 1; while (e) { if (e & 1) r = mulm(r, a, p); a = mulm(a, a, p); e >>= 1; } return r;
}
static inline uint64_t invm(uint64_t a, uint64_t p) { return powm(a, p - 2, p); }
static uint64_t frac_mod(int64_t num, int64_t den, uint64_t p) {
    uint64_t n = (num >= 0) ? (uint64_t)num % p : (p - ((uint64_t)(-num) % p)) % p;
    return mulm(n, invm((uint64_t)den % p, p), p);
}

static const char *OPN[10] = {"leaf","inv","half","minus","sqr","add","mul","avg","sub","div"};
static const char *LN[5] = {"a","b","x","1","2"};
static const char *TN[4] = {"exp","ln","sin","cos"};

typedef struct { uint64_t v1[GPTS], v2[GPTS]; } FP;
typedef struct { uint8_t op, sz, vm; uint16_t om; int32_t l, r; FP fp; } Node;

static uint64_t hfp(const FP *f) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < GPTS; i++) { h ^= f->v1[i]; h *= 1099511628211ULL; h ^= f->v2[i]; h *= 1099511628211ULL; }
    return h ? h : 1;
}
static int eu(int op, const FP *a, FP *o) {
    int ok = 0;
    for (int i = 0; i < GPTS; i++) {
        if (a->v1[i] == REFUSED) { o->v1[i] = o->v2[i] = REFUSED; continue; }
        if (op == 1) {
            if (!a->v1[i] && !a->v2[i]) { o->v1[i] = o->v2[i] = REFUSED; continue; }
            o->v1[i] = a->v1[i] ? invm(a->v1[i], P1) : 0; o->v2[i] = a->v2[i] ? invm(a->v2[i], P2) : 0;
        } else if (op == 2) { o->v1[i] = mulm(a->v1[i], INV2_P1, P1); o->v2[i] = mulm(a->v2[i], INV2_P2, P2); }
        else if (op == 3) { o->v1[i] = a->v1[i] ? P1 - a->v1[i] : 0; o->v2[i] = a->v2[i] ? P2 - a->v2[i] : 0; }
        else { o->v1[i] = mulm(a->v1[i], a->v1[i], P1); o->v2[i] = mulm(a->v2[i], a->v2[i], P2); }
        ok = 1;
    }
    return ok;
}
static int eb(int op, const FP *a, const FP *b, FP *o) {
    int ok = 0;
    for (int i = 0; i < GPTS; i++) {
        if (a->v1[i] == REFUSED || b->v1[i] == REFUSED) { o->v1[i] = o->v2[i] = REFUSED; continue; }
        if (op == 5) { o->v1[i] = addm(a->v1[i], b->v1[i], P1); o->v2[i] = addm(a->v2[i], b->v2[i], P2); }
        else if (op == 6) { o->v1[i] = mulm(a->v1[i], b->v1[i], P1); o->v2[i] = mulm(a->v2[i], b->v2[i], P2); }
        else if (op == 7) { o->v1[i] = mulm(addm(a->v1[i], b->v1[i], P1), INV2_P1, P1); o->v2[i] = mulm(addm(a->v2[i], b->v2[i], P2), INV2_P2, P2); }
        else if (op == 8) { o->v1[i] = subm(a->v1[i], b->v1[i], P1); o->v2[i] = subm(a->v2[i], b->v2[i], P2); }
        else {
            if (!b->v1[i] && !b->v2[i]) { o->v1[i] = o->v2[i] = REFUSED; continue; }
            o->v1[i] = b->v1[i] ? mulm(a->v1[i], invm(b->v1[i], P1), P1) : 0;
            o->v2[i] = b->v2[i] ? mulm(a->v2[i], invm(b->v2[i], P2), P2) : 0;
        }
        ok = 1;
    }
    return ok;
}
static int eval_n(const Node *ns, int32_t idx, const double *env, double *out) {
    const Node *nd = &ns[idx];
    if (nd->op == 0) { *out = env[nd->l]; return 1; }
    double a, b;
    if (!eval_n(ns, nd->l, env, &a)) return 0;
    if (nd->op <= 4) {
        if (nd->op == 1) { if (a == 0.0) return 0; *out = 1.0 / a; }
        else if (nd->op == 2) *out = 0.5 * a;
        else if (nd->op == 3) *out = -a;
        else *out = a * a;
        return isfinite(*out);
    }
    if (!eval_n(ns, nd->r, env, &b)) return 0;
    if (nd->op == 5) *out = a + b;
    else if (nd->op == 6) *out = a * b;
    else if (nd->op == 7) *out = 0.5 * (a + b);
    else if (nd->op == 8) *out = a - b;
    else { if (b == 0.0) return 0; *out = a / b; }
    return isfinite(*out);
}
static void fmt_n(const Node *ns, int32_t idx, char *buf, size_t *pos, size_t cap) {
    const Node *nd = &ns[idx];
    if (nd->op == 0) { *pos += snprintf(buf + *pos, cap - *pos, "%s", LN[nd->l]); return; }
    *pos += snprintf(buf + *pos, cap - *pos, "%s(", OPN[nd->op]);
    fmt_n(ns, nd->l, buf, pos, cap);
    if (nd->op >= 5) { *pos += snprintf(buf + *pos, cap - *pos, ", "); fmt_n(ns, nd->r, buf, pos, cap); }
    *pos += snprintf(buf + *pos, cap - *pos, ")");
}
static inline int approx_eq(double a, double b, double tol) {
    if (!isfinite(a) || !isfinite(b)) return 0;
    double sc = fabs(b) > 1.0 ? fabs(b) : 1.0;
    return fabs(a - b) <= tol * sc;
}

static const double X_TEST[10] = {-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0};

static int run_2v(const Node *ns, int32_t ia, int32_t ib, double a0, double b0, double x, int N, double *lim) {
    double a = a0, b = b0, last6[6];
    for (int s = 1; s <= N; s++) {
        double env[5] = {a, b, x, 1.0, 2.0};
        double na, nb;
        if (!eval_n(ns, ia, env, &na) || !eval_n(ns, ib, env, &nb)) return 0;
        if (fabs(na) > 1e100 || fabs(nb) > 1e100) return 0;
        a = na; b = nb;
        if (s > N - 6) last6[s - (N - 5)] = a;
    }
    if (fabs(a) > 1e10) return 0;
    double tmax = 0.0;
    for (int i = 1; i < 6; i++) { double d = fabs(last6[i] - last6[i-1]); if (d > tmax) tmax = d; }
    if (tmax < 1e-8) { *lim = a; return 1; }
    double d0 = fabs(last6[1] - last6[0]), d4 = fabs(last6[5] - last6[4]);
    if (d4 < 0.98 * d0 && tmax < 1e-2) { *lim = a; return 2; }
    return 0;
}

int main(void) {
    struct timespec s0, s1; clock_gettime(CLOCK_MONOTONIC, &s0);
    int64_t an[7]={2,3,1,-1,5,7,1}, ad[7]={1,1,2,3,3,2,1};
    int64_t bn[7]={3,5,4,2,7,1,2}, bd[7]={1,1,1,1,1,1,1};
    int64_t xn[7]={5,2,3,7,-1,3,0}, xd[7]={1,1,2,5,2,7,1};
    FP lfs[5];
    for (int i = 0; i < 7; i++) {
        lfs[0].v1[i] = frac_mod(an[i], ad[i], P1); lfs[0].v2[i] = frac_mod(an[i], ad[i], P2);
        lfs[1].v1[i] = frac_mod(bn[i], bd[i], P1); lfs[1].v2[i] = frac_mod(bn[i], bd[i], P2);
        lfs[2].v1[i] = frac_mod(xn[i], xd[i], P1); lfs[2].v2[i] = frac_mod(xn[i], xd[i], P2);
        lfs[3].v1[i] = 1; lfs[3].v2[i] = 1; lfs[4].v1[i] = 2; lfs[4].v2[i] = 2;
    }
    const uint8_t vms[5] = {1, 2, 4, 0, 0};
    size_t hcap = 1 << 16; int32_t *ht = malloc(hcap * sizeof(int32_t)); memset(ht, -1, hcap * sizeof(int32_t));
    Node *ns = malloc((1 << 15) * sizeof(Node));
    int32_t ls[5], le[5], tot = 0;
    ls[0] = 0;
    for (int i = 0; i < 5; i++) {
        uint64_t h = hfp(&lfs[i]) & (hcap - 1);
        while (ht[h] != -1) h = (h + 1) & (hcap - 1);
        ht[h] = tot; Node nd = {0, 0, vms[i], 0, i, -1, lfs[i]}; ns[tot++] = nd;
    }
    le[0] = tot;
    for (int s = 1; s <= 2; s++) {
        ls[s] = tot;
        for (int32_t i = ls[s-1]; i < le[s-1]; i++) for (int u = 1; u <= 4; u++) {
            FP f; if (!eu(u, &ns[i].fp, &f)) continue;
            uint64_t h = hfp(&f) & (hcap - 1); int dup = 0;
            while (ht[h] != -1) { if (!memcmp(&ns[ht[h]].fp, &f, sizeof(FP))) { dup = 1; break; } h = (h + 1) & (hcap - 1); }
            if (dup) continue;
            ht[h] = tot; Node nd = {(uint8_t)u, (uint8_t)s, ns[i].vm, (uint16_t)(ns[i].om | (1<<(u-1))), i, -1, f}; ns[tot++] = nd;
        }
        for (int l = 0; l < s; l++) {
            int r = s - 1 - l;
            for (int32_t i = ls[l]; i < le[l]; i++) for (int32_t j = ls[r]; j < le[r]; j++) for (int b = 5; b <= 9; b++) {
                if (b <= 7 && (l > r || (l == r && i > j))) continue;
                FP f; if (!eb(b, &ns[i].fp, &ns[j].fp, &f)) continue;
                uint64_t h = hfp(&f) & (hcap - 1); int dup = 0;
                while (ht[h] != -1) { if (!memcmp(&ns[ht[h]].fp, &f, sizeof(FP))) { dup = 1; break; } h = (h + 1) & (hcap - 1); }
                if (dup) continue;
                ht[h] = tot; Node nd = {(uint8_t)b, (uint8_t)s, (uint8_t)(ns[i].vm | ns[j].vm),
                                        (uint16_t)(ns[i].om | ns[j].om | (1<<(b-1))), i, j, f}; ns[tot++] = nd;
            }
        }
        le[s] = tot;
    }

    double tv[4][10]; int tok[4][10];
    for (int xi = 0; xi < 10; xi++) {
        double x = X_TEST[xi];
        tv[0][xi] = exp(x); tok[0][xi] = 1;
        tok[1][xi] = (x > 0.0); if (tok[1][xi]) tv[1][xi] = log(x);
        tv[2][xi] = sin(x); tok[2][xi] = 1;
        tv[3][xi] = cos(x); tok[3][xi] = 1;
    }

    // Collect candidates: f_a uses b (coupled!) and (a or b), f_b uses b (or a), total size <= 3 (or 4)
    int32_t c1[200], n1 = 0, c2[2000], n2 = 0;
    for (int32_t i = ls[1]; i < le[1]; i++) if (ns[i].vm & 3) c1[n1++] = i;
    for (int32_t i = ls[2]; i < le[2]; i++) if (ns[i].vm & 3) c2[n2++] = i;

    int64_t pairs = 0, matches = 0;
    // Test (s1, s2) in {(1,1), (1,2), (2,1)} => total size 2 and 3
    int combos[3][2] = {{1,1},{1,2},{2,1}};
    for (int ci = 0; ci < 3; ci++) {
        int32_t *L1 = combos[ci][0] == 1 ? c1 : c2; int N1 = combos[ci][0] == 1 ? n1 : n2;
        int32_t *L2 = combos[ci][1] == 1 ? c1 : c2; int N2 = combos[ci][1] == 1 ? n1 : n2;
        #pragma omp parallel for schedule(dynamic, 4) reduction(+:pairs,matches)
        for (int i = 0; i < N1; i++) {
            int32_t ia = L1[i];
            if (!(ns[ia].vm & 2)) continue; // f_a must depend on b
            for (int j = 0; j < N2; j++) {
                int32_t ib = L2[j];
                if (!((ns[ia].vm | ns[ib].vm) & 4)) continue; // must depend on x
                pairs++;
                for (int a0k = 0; a0k < 3; a0k++) for (int b0k = 0; b0k < 2; b0k++) {
                    double lim[10]; int ok[10], okc = 0, fc = 0;
                    for (int xi = 0; xi < 10; xi++) {
                        double x = X_TEST[xi];
                        double a0 = a0k == 0 ? 0.0 : (a0k == 1 ? 1.0 : x);
                        double b0 = b0k == 0 ? 1.0 : x;
                        int rc = run_2v(ns, ia, ib, a0, b0, x, 60, &lim[xi]);
                        ok[xi] = (rc > 0);
                        if (ok[xi]) okc++; else { fc++; if (fc > 7) break; }
                    }
                    if (okc < 3) continue;
                    for (int u = 0; u < 4; u++) {
                        int m = 0, bad = 0;
                        for (int xi = 0; xi < 10; xi++) {
                            if (!ok[xi] || !tok[u][xi]) continue;
                            if (approx_eq(lim[xi], tv[u][xi], 1e-6)) m++;
                            else { bad = 1; break; }
                        }
                        if (!bad && m >= 3) {
                            char sa[128], sb[128]; size_t pa = 0, pb = 0;
                            fmt_n(ns, ia, sa, &pa, sizeof(sa)); fmt_n(ns, ib, sb, &pb, sizeof(sb));
                            #pragma omp critical
                            printf("MATCH n=%d %s: (%s, %s) init=(%d,%d) m=%d\n",
                                   combos[ci][0]+combos[ci][1], TN[u], sa, sb, a0k, b0k, m);
                            matches++;
                        }
                    }
                }
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &s1);
    printf("coupled2_free n<=3 done: pairs=%lld, matches=%lld, elapsed=%.2fs\n",
           (long long)pairs, (long long)matches, (s1.tv_sec - s0.tv_sec) + 1e-9*(s1.tv_nsec - s0.tv_nsec));
    return 0;
}
