/*
 * Mechanical enumeration of 3-variable coupled rational systems (A', t', k')
 * with NO external counter:
 *   f_A(A, t): all size-1 binary rational ops using both A and t (7 distinct)
 *   f_k(k, 1, 2): all size-1 rational ops containing k
 *   f_t(t, k, x, 1, 2): all size <= max_st rational ops containing t and x
 * Total size n = size(f_A) + size(f_t) + size(f_k) = 2 + size(f_t).
 * Starting values: A0 in {0, 1}, t0 in {1, x}, k0 = 1.
 * Readout: first coordinate A_m only (t_m and k_m are NOT required to converge).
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
    uint64_t r = 1;
    while (e) { if (e & 1) r = mulm(r, a, p); a = mulm(a, a, p); e >>= 1; }
    return r;
}
static inline uint64_t invm(uint64_t a, uint64_t p) { return powm(a, p - 2, p); }
static uint64_t frac_mod(int64_t num, int64_t den, uint64_t p) {
    uint64_t n = (num >= 0) ? (uint64_t)num % p : (p - ((uint64_t)(-num) % p)) % p;
    uint64_t d = (uint64_t)den % p;
    return mulm(n, invm(d, p), p);
}

static const char *OPN[10] = {"leaf","inv","half","minus","sqr","add","mul","avg","sub","div"};

typedef struct { uint64_t v1[GPTS], v2[GPTS]; } FP;
typedef struct {
    uint8_t op, size, vm;
    uint16_t om;
    int32_t l, r;
    FP fp;
} Node;

typedef struct {
    Node *ns; int32_t cnt, cap;
    int32_t ls[8], le[8];
    const char *lnames[5];
    int nleaves, gpts;
} Pool;

static uint64_t hfp(const FP *f, int g) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < g; i++) { h ^= f->v1[i]; h *= 1099511628211ULL; h ^= f->v2[i]; h *= 1099511628211ULL; }
    return h ? h : 1;
}

static int eu(int op, const FP *a, FP *o, int g) {
    int ok = 0;
    for (int i = 0; i < g; i++) {
        if (a->v1[i] == REFUSED) { o->v1[i] = o->v2[i] = REFUSED; continue; }
        if (op == 1) {
            if (!a->v1[i] && !a->v2[i]) { o->v1[i] = o->v2[i] = REFUSED; continue; }
            o->v1[i] = a->v1[i] ? invm(a->v1[i], P1) : 0;
            o->v2[i] = a->v2[i] ? invm(a->v2[i], P2) : 0;
        } else if (op == 2) { o->v1[i] = mulm(a->v1[i], INV2_P1, P1); o->v2[i] = mulm(a->v2[i], INV2_P2, P2); }
        else if (op == 3) { o->v1[i] = a->v1[i] ? P1 - a->v1[i] : 0; o->v2[i] = a->v2[i] ? P2 - a->v2[i] : 0; }
        else { o->v1[i] = mulm(a->v1[i], a->v1[i], P1); o->v2[i] = mulm(a->v2[i], a->v2[i], P2); }
        ok = 1;
    }
    return ok;
}

static int eb(int op, const FP *a, const FP *b, FP *o, int g) {
    int ok = 0;
    for (int i = 0; i < g; i++) {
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

static void build_pool(Pool *P, int nl, const char **names, const uint8_t *vms, const FP *lfs, int g, int maxs) {
    P->nleaves = nl; P->gpts = g;
    for (int i = 0; i < nl; i++) P->lnames[i] = names[i];
    P->cap = 1 << 17; P->cnt = 0;
    P->ns = malloc(P->cap * sizeof(Node));
    size_t hcap = 1 << 19;
    int32_t *ht = malloc(hcap * sizeof(int32_t));
    memset(ht, -1, hcap * sizeof(int32_t));

    P->ls[0] = 0;
    for (int i = 0; i < nl; i++) {
        uint64_t h = hfp(&lfs[i], g) & (hcap - 1);
        while (ht[h] != -1) h = (h + 1) & (hcap - 1);
        ht[h] = P->cnt;
        Node nd = {0, 0, vms[i], 0, i, -1, lfs[i]};
        P->ns[P->cnt++] = nd;
    }
    P->le[0] = P->cnt;

    for (int s = 1; s <= maxs; s++) {
        P->ls[s] = P->cnt;
        for (int32_t i = P->ls[s-1]; i < P->le[s-1]; i++) for (int u = 1; u <= 4; u++) {
            FP f; if (!eu(u, &P->ns[i].fp, &f, g)) continue;
            uint64_t h = hfp(&f, g) & (hcap - 1);
            int dup = 0;
            while (ht[h] != -1) { if (!memcmp(&P->ns[ht[h]].fp, &f, sizeof(FP))) { dup = 1; break; } h = (h + 1) & (hcap - 1); }
            if (dup) continue;
            if (P->cnt >= P->cap) { P->cap *= 2; P->ns = realloc(P->ns, P->cap * sizeof(Node)); }
            if ((size_t)P->cnt * 2 >= hcap) {
                hcap *= 2; free(ht); ht = malloc(hcap * sizeof(int32_t)); memset(ht, -1, hcap * sizeof(int32_t));
                for (int32_t k = 0; k < P->cnt; k++) { uint64_t hk = hfp(&P->ns[k].fp, g) & (hcap - 1); while (ht[hk] != -1) hk = (hk + 1) & (hcap - 1); ht[hk] = k; }
                h = hfp(&f, g) & (hcap - 1); while (ht[h] != -1) h = (h + 1) & (hcap - 1);
            }
            ht[h] = P->cnt;
            Node nd = {(uint8_t)u, (uint8_t)s, P->ns[i].vm, (uint16_t)(P->ns[i].om | (1<<(u-1))), i, -1, f};
            P->ns[P->cnt++] = nd;
        }
        for (int l = 0; l < s; l++) {
            int r = s - 1 - l;
            for (int32_t i = P->ls[l]; i < P->le[l]; i++) for (int32_t j = P->ls[r]; j < P->le[r]; j++) for (int b = 5; b <= 9; b++) {
                if (b <= 7 && (l > r || (l == r && i > j))) continue;
                FP f; if (!eb(b, &P->ns[i].fp, &P->ns[j].fp, &f, g)) continue;
                uint64_t h = hfp(&f, g) & (hcap - 1);
                int dup = 0;
                while (ht[h] != -1) { if (!memcmp(&P->ns[ht[h]].fp, &f, sizeof(FP))) { dup = 1; break; } h = (h + 1) & (hcap - 1); }
                if (dup) continue;
                if (P->cnt >= P->cap) { P->cap *= 2; P->ns = realloc(P->ns, P->cap * sizeof(Node)); }
                if ((size_t)P->cnt * 2 >= hcap) {
                    hcap *= 2; free(ht); ht = malloc(hcap * sizeof(int32_t)); memset(ht, -1, hcap * sizeof(int32_t));
                    for (int32_t k = 0; k < P->cnt; k++) { uint64_t hk = hfp(&P->ns[k].fp, g) & (hcap - 1); while (ht[hk] != -1) hk = (hk + 1) & (hcap - 1); ht[hk] = k; }
                    h = hfp(&f, g) & (hcap - 1); while (ht[h] != -1) h = (h + 1) & (hcap - 1);
                }
                ht[h] = P->cnt;
                Node nd = {(uint8_t)b, (uint8_t)s, (uint8_t)(P->ns[i].vm | P->ns[j].vm),
                           (uint16_t)(P->ns[i].om | P->ns[j].om | (1<<(b-1))), i, j, f};
                P->ns[P->cnt++] = nd;
            }
        }
        P->le[s] = P->cnt;
    }
    free(ht);
}

static int eval_f(const Pool *P, int32_t idx, const double *env, double *out) {
    const Node *nd = &P->ns[idx];
    if (nd->op == 0) { *out = env[nd->l]; return 1; }
    double a, b;
    if (!eval_f(P, nd->l, env, &a)) return 0;
    if (nd->op <= 4) {
        if (nd->op == 1) { if (a == 0.0) return 0; *out = 1.0 / a; }
        else if (nd->op == 2) *out = 0.5 * a;
        else if (nd->op == 3) *out = -a;
        else *out = a * a;
        return isfinite(*out);
    }
    if (!eval_f(P, nd->r, env, &b)) return 0;
    if (nd->op == 5) *out = a + b;
    else if (nd->op == 6) *out = a * b;
    else if (nd->op == 7) *out = 0.5 * (a + b);
    else if (nd->op == 8) *out = a - b;
    else { if (b == 0.0) return 0; *out = a / b; }
    return isfinite(*out);
}

static void fmt_node(const Pool *P, int32_t idx, char *buf, size_t *pos, size_t cap) {
    const Node *nd = &P->ns[idx];
    if (nd->op == 0) { *pos += snprintf(buf + *pos, cap - *pos, "%s", P->lnames[nd->l]); return; }
    *pos += snprintf(buf + *pos, cap - *pos, "%s(", OPN[nd->op]);
    fmt_node(P, nd->l, buf, pos, cap);
    if (nd->op >= 5) { *pos += snprintf(buf + *pos, cap - *pos, ", "); fmt_node(P, nd->r, buf, pos, cap); }
    *pos += snprintf(buf + *pos, cap - *pos, ")");
}

static void fmt_ops(uint16_t m, char *buf, size_t cap) {
    size_t pos = 0; int first = 1;
    for (int op = 1; op <= 9; op++) if (m & (1<<(op-1))) {
        pos += snprintf(buf + pos, cap - pos, "%s%s", first ? "" : ";", OPN[op]); first = 0;
    }
    buf[pos] = '\0';
}

static inline int approx_eq(double a, double b, double tol) {
    if (!isfinite(a) || !isfinite(b)) return 0;
    double sc = fabs(b) > 1.0 ? fabs(b) : 1.0;
    return fabs(a - b) <= tol * sc;
}

static const double X_TEST[10] = {-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0};
static const char *TARGETS[4] = {"exp", "ln", "sin", "cos"};

static int eval_target(int u, double x, double *out) {
    if (u == 0) { *out = exp(x); return 1; }
    if (u == 1) { if (x <= 0.0) return 0; *out = log(x); return 1; }
    if (u == 2) { *out = sin(x); return 1; }
    *out = cos(x); return 1;
}

static int run_sys(const Pool *Pt, const Pool *Pk, int fA_op, int fA_swap,
                   int32_t it, int32_t ik, double A0, double t0, double x, int N, double *lim) {
    double A = A0, t = t0, k = 1.0;
    double seq[85]; seq[0] = A;
    for (int s = 1; s <= N; s++) {
        double nA, nt, nk;
        double a1 = fA_swap ? t : A, a2 = fA_swap ? A : t;
        if (fA_op == 5) nA = a1 + a2;
        else if (fA_op == 6) nA = a1 * a2;
        else if (fA_op == 7) nA = 0.5 * (a1 + a2);
        else if (fA_op == 8) nA = a1 - a2;
        else { if (a2 == 0.0) return 0; nA = a1 / a2; }
        double envt[5] = {t, k, x, 1.0, 2.0};
        double envk[3] = {k, 1.0, 2.0};
        if (!eval_f(Pt, it, envt, &nt) || !eval_f(Pk, ik, envk, &nk)) return 0;
        if (!isfinite(nA) || fabs(nA) > 1e100 || fabs(nt) > 1e100 || fabs(nk) > 1e100) return 0;
        A = nA; t = nt; k = nk;
        seq[s] = A;
    }
    if (fabs(A) > 1e10) return 0;
    double tmax = 0.0;
    for (int s = N - 4; s <= N; s++) { double d = fabs(seq[s] - seq[s-1]); if (d > tmax) tmax = d; }
    if (tmax < 1e-8) { *lim = A; return 1; }
    double d0 = fabs(seq[N-4] - seq[N-5]), d4 = fabs(seq[N] - seq[N-1]);
    if (d4 < 0.98 * d0 && tmax < 1e-2) { *lim = A; return 2; }
    return 0;
}

int main(void) {
    struct timespec s0, s1;
    clock_gettime(CLOCK_MONOTONIC, &s0);

    int64_t tn[7]={2,3,1,-1,5,7,1}, td[7]={1,1,2,3,3,2,1};
    int64_t kn[7]={3,5,4,2,7,1,2}, kd[7]={1,1,1,1,1,1,1};
    int64_t xn[7]={5,2,3,7,-1,3,0}, xd[7]={1,1,2,5,2,7,1};
    FP lt[5], lk[3];
    for (int i = 0; i < 7; i++) {
        lt[0].v1[i] = frac_mod(tn[i], td[i], P1); lt[0].v2[i] = frac_mod(tn[i], td[i], P2);
        lt[1].v1[i] = frac_mod(kn[i], kd[i], P1); lt[1].v2[i] = frac_mod(kn[i], kd[i], P2);
        lt[2].v1[i] = frac_mod(xn[i], xd[i], P1); lt[2].v2[i] = frac_mod(xn[i], xd[i], P2);
        lt[3].v1[i] = 1; lt[3].v2[i] = 1;
        lt[4].v1[i] = 2; lt[4].v2[i] = 2;
        lk[0] = lt[1]; lk[1] = lt[3]; lk[2] = lt[4];
    }
    const char *nt[5] = {"t","k","x","1","2"}; uint8_t vmt[5] = {1,2,4,0,0};
    const char *nk[3] = {"k","1","2"}; uint8_t vmk[3] = {1,0,0};
    Pool Pt, Pk;
    build_pool(&Pt, 5, nt, vmt, lt, 7, 2);
    build_pool(&Pk, 3, nk, vmk, lk, 7, 1);

    // Collect size-1 f_k containing k, and size 1..2 f_t containing t and x
    int32_t klist[64], kcnt = 0;
    for (int32_t i = Pk.ls[1]; i < Pk.le[1]; i++) if (Pk.ns[i].vm & 1) klist[kcnt++] = i;
    int32_t tlist[4096], tcnt = 0;
    for (int s = 1; s <= 2; s++)
        for (int32_t i = Pt.ls[s]; i < Pt.le[s]; i++)
            if ((Pt.ns[i].vm & 5) == 5) tlist[tcnt++] = i; // contains t and x

    // 7 distinct size-1 binary ops on (A, t)
    int fA_ops[7]  = {5, 6, 7, 8, 8, 9, 9};
    int fA_swp[7]  = {0, 0, 0, 0, 1, 0, 1};
    const char *fA_str[7] = {"add(A, t)","mul(A, t)","avg(A, t)","sub(A, t)","sub(t, A)","div(A, t)","div(t, A)"};

    double tv[4][10]; int tok[4][10], tdom[4] = {0};
    for (int u = 0; u < 4; u++) for (int xi = 0; xi < 10; xi++) {
        tok[u][xi] = eval_target(u, X_TEST[xi], &tv[u][xi]);
        if (tok[u][xi]) tdom[u]++;
    }

    FILE *fcsv = fopen("recheck_coupled3_matches.csv", "w");
    fprintf(fcsv, "total_size,target,f_A,f_t,f_k,init,used_ops,matched_x_count,domain_x_count,domain_status\n");

    int64_t total_sys = (int64_t)7 * kcnt * tcnt * 4;
    int64_t matches = 0;

    #pragma omp parallel for schedule(dynamic, 4) reduction(+:matches)
    for (int ti = 0; ti < tcnt; ti++) {
        int32_t it = tlist[ti];
        for (int ki = 0; ki < kcnt; ki++) {
            int32_t ik = klist[ki];
            for (int ai = 0; ai < 7; ai++) {
                for (int a0i = 0; a0i < 2; a0i++) {
                    for (int t0k = 0; t0k < 2; t0k++) {
                        double lim[10]; int ok[10], okc = 0, failc = 0;
                        for (int xi = 0; xi < 10; xi++) {
                            double t0v = t0k == 0 ? 1.0 : X_TEST[xi];
                            int rc = run_sys(&Pt, &Pk, fA_ops[ai], fA_swp[ai], it, ik, (double)a0i, t0v, X_TEST[xi], 60, &lim[xi]);
                            ok[xi] = (rc > 0);
                            if (ok[xi]) okc++; else { failc++; if (failc > 7) break; }
                        }
                        if (okc < 3) continue;
                        for (int u = 0; u < 4; u++) {
                            int mxs = 0, bad = 0;
                            for (int xi = 0; xi < 10; xi++) {
                                if (!ok[xi] || !tok[u][xi]) continue;
                                if (approx_eq(lim[xi], tv[u][xi], 1e-6)) mxs++;
                                else { bad = 1; break; }
                            }
                            if (!bad && mxs >= 3) {
                                char st[256], sk[128], ops[128];
                                size_t pt = 0, pk = 0;
                                fmt_node(&Pt, it, st, &pt, sizeof(st));
                                fmt_node(&Pk, ik, sk, &pk, sizeof(sk));
                                uint16_t om = Pt.ns[it].om | Pk.ns[ik].om | (1 << (fA_ops[ai] - 1));
                                fmt_ops(om, ops, sizeof(ops));
                                int tsz = 2 + Pt.ns[it].size;
                                const char *cov = (mxs == tdom[u]) ? "strict_on_grid" : "domain_restricted";
                                #pragma omp critical
                                {
                                    fprintf(fcsv, "%d,%s,\"%s\",\"%s\",\"%s\",\"(%d, %s, 1)\",%s,%d,%d,%s\n",
                                            tsz, TARGETS[u], fA_str[ai], st, sk, a0i, t0k ? "x" : "1",
                                            ops, mxs, tdom[u], cov);
                                }
                                matches++;
                            }
                        }
                    }
                }
            }
        }
    }
    fclose(fcsv);
    clock_gettime(CLOCK_MONOTONIC, &s1);
    double dt = (s1.tv_sec - s0.tv_sec) + 1e-9 * (s1.tv_nsec - s0.tv_nsec);
    printf("coupled3 done: f_A=7, f_k=%d, f_t=%d, instances=%lld, matches=%lld, elapsed=%.2fs\n",
           kcnt, tcnt, (long long)total_sys, (long long)matches, dt);
    return 0;
}
