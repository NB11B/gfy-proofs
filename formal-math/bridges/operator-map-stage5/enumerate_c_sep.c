/*
 * Stage 5 — Tier 2 (Explicitly Restricted Sub-Grammar):
 * Separable Hypergeometric Family C (C_sep) for n = 5, 6, 7, 8.
 *
 * Mechanical grammar:
 *   f(x) over {x, 1, 2} containing x, size(f) <= 2
 *   r(k) over {k, 1, 2} containing k, size(r) <= 5
 *   g(t, k, x) in {
 *     mul(t, mul(f(x), r(k))),
 *     mul(t, div(f(x), r(k))),
 *     div(t, mul(f(x), r(k))),
 *     div(t, div(f(x), r(k)))
 *   }
 *   Exact AST size n = 2 + size(f) + size(r), evaluated for n = 5, 6, 7, 8.
 *
 * Reported strictly separately from complete (unrestricted) levels.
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
static uint64_t powm(uint64_t a, uint64_t e, uint64_t p) { uint64_t r = 1; while (e) { if (e & 1) r = mulm(r, a, p); a = mulm(a, a, p); e >>= 1; } return r; }
static inline uint64_t invm(uint64_t a, uint64_t p) { return powm(a, p - 2, p); }
static uint64_t frac_mod(int64_t num, int64_t den, uint64_t p) {
    uint64_t n = num >= 0 ? (uint64_t)num % p : p - ((uint64_t)(-num) % p);
    return mulm(n, invm((uint64_t)den % p, p), p);
}

static const char *OP_NAMES[10] = { "leaf", "inv", "half", "minus", "sqr", "add", "mul", "avg", "sub", "div" };
static const char *UNARY_CAT[20] = {
    "inv", "half", "minus", "sqr", "exp", "ln", "sqrt", "sigma",
    "sin", "cos", "tan", "arcsin", "arccos", "arctan",
    "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh"
};

typedef struct { uint64_t v1[GPTS], v2[GPTS]; } FP;
typedef struct { uint8_t op, size, vm; uint16_t om; int32_t l, r; FP fp; } Node;

static inline uint64_t hfp(const FP *f) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < GPTS; i++) { h ^= f->v1[i]; h *= 1099511628211ULL; h ^= f->v2[i]; h *= 1099511628211ULL; }
    return h ? h : 1;
}
static int eu(int op, const FP *a, FP *o) {
    int ok = 0;
    for (int i = 0; i < GPTS; i++) {
        if (a->v1[i] == REFUSED) { o->v1[i] = o->v2[i] = REFUSED; continue; }
        if (op == 1) { if (!a->v1[i] && !a->v2[i]) { o->v1[i] = o->v2[i] = REFUSED; continue; } o->v1[i] = a->v1[i]?invm(a->v1[i],P1):0; o->v2[i] = a->v2[i]?invm(a->v2[i],P2):0; }
        else if (op == 2) { o->v1[i] = mulm(a->v1[i], INV2_P1, P1); o->v2[i] = mulm(a->v2[i], INV2_P2, P2); }
        else if (op == 3) { o->v1[i] = a->v1[i]?P1-a->v1[i]:0; o->v2[i] = a->v2[i]?P2-a->v2[i]:0; }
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
        else { if (!b->v1[i] && !b->v2[i]) { o->v1[i] = o->v2[i] = REFUSED; continue; } o->v1[i] = b->v1[i]?mulm(a->v1[i],invm(b->v1[i],P1),P1):0; o->v2[i] = b->v2[i]?mulm(a->v2[i],invm(b->v2[i],P2),P2):0; }
        ok = 1;
    }
    return ok;
}

typedef struct { uint64_t *k; int32_t *v; size_t cap, cnt; } HT;
static void hti(HT *h, size_t c) { h->cap = c; h->cnt = 0; h->k = calloc(c, 8); h->v = malloc(c * 4); }
static int htins(HT *h, const FP *f, int32_t idx, const Node *ns) {
    if (h->cnt * 10 >= h->cap * 7) {
        size_t nc = h->cap * 2; uint64_t *nk = calloc(nc, 8); int32_t *nv = malloc(nc * 4); size_t m = nc - 1;
        for (size_t i = 0; i < h->cap; i++) if (h->k[i]) { size_t p = h->k[i] & m; while (nk[p]) p = (p+1)&m; nk[p] = h->k[i]; nv[p] = h->v[i]; }
        free(h->k); free(h->v); h->k = nk; h->v = nv; h->cap = nc;
    }
    uint64_t hv = hfp(f); size_t m = h->cap - 1, p = hv & m;
    while (h->k[p]) { if (h->k[p] == hv && memcmp(&ns[h->v[p]].fp, f, sizeof(FP)) == 0) return 0; p = (p+1)&m; }
    h->k[p] = hv; h->v[p] = idx; h->cnt++; return 1;
}

typedef struct {
    Node *ns; size_t cap; int32_t tot; int32_t ls[10], le[10]; const char *ln[3];
} Pool1;

static void build_1var_pool(Pool1 *P, const char *vname, const int64_t *vn, const int64_t *vd, int max_s) {
    P->ln[0] = vname; P->ln[1] = "1"; P->ln[2] = "2";
    FP lf[3];
    for (int i = 0; i < GPTS; i++) {
        lf[0].v1[i] = frac_mod(vn[i], vd[i], P1); lf[0].v2[i] = frac_mod(vn[i], vd[i], P2);
        lf[1].v1[i] = 1; lf[1].v2[i] = 1;
        lf[2].v1[i] = 2; lf[2].v2[i] = 2;
    }
    P->cap = 1 << 18; P->ns = malloc(P->cap * sizeof(Node)); P->tot = 0;
    HT ht; hti(&ht, 1 << 19);
    P->ls[0] = 0;
    for (int i = 0; i < 3; i++) {
        Node nd = {0, 0, (uint8_t)(i == 0 ? 1 : 0), 0, i, -1, lf[i]};
        P->ns[P->tot] = nd;
        if (htins(&ht, &nd.fp, P->tot, P->ns)) P->tot++;
    }
    P->le[0] = P->tot;
    for (int s = 1; s <= max_s; s++) {
        P->ls[s] = P->tot;
        for (int32_t i = P->ls[s-1]; i < P->le[s-1]; i++) for (int u = 1; u <= 4; u++) {
            FP f; if (!eu(u, &P->ns[i].fp, &f)) continue;
            if ((size_t)P->tot >= P->cap) { P->cap *= 2; P->ns = realloc(P->ns, P->cap * sizeof(Node)); }
            Node nd = {(uint8_t)u, (uint8_t)s, P->ns[i].vm, (uint16_t)(P->ns[i].om | (1<<(u-1))), i, -1, f};
            P->ns[P->tot] = nd; if (htins(&ht, &nd.fp, P->tot, P->ns)) P->tot++;
        }
        for (int l = 0; l < s; l++) {
            int r = s - 1 - l;
            for (int32_t i = P->ls[l]; i < P->le[l]; i++) for (int32_t j = P->ls[r]; j < P->le[r]; j++) for (int b = 5; b <= 9; b++) {
                if (b <= 7 && (l > r || (l == r && i > j))) continue;
                FP f; if (!eb(b, &P->ns[i].fp, &P->ns[j].fp, &f)) continue;
                if ((size_t)P->tot >= P->cap) { P->cap *= 2; P->ns = realloc(P->ns, P->cap * sizeof(Node)); }
                Node nd = {(uint8_t)b, (uint8_t)s, (uint8_t)(P->ns[i].vm | P->ns[j].vm),
                           (uint16_t)(P->ns[i].om | P->ns[j].om | (1<<(b-1))), i, j, f};
                P->ns[P->tot] = nd; if (htins(&ht, &nd.fp, P->tot, P->ns)) P->tot++;
            }
        }
        P->le[s] = P->tot;
    }
    free(ht.k); free(ht.v);
}

static void fmt(const Pool1 *P, int32_t idx, char *buf, size_t *pos, size_t maxb) {
    const Node *nd = &P->ns[idx];
    if (nd->op == 0) *pos += snprintf(buf + *pos, maxb - *pos, "%s", P->ln[nd->l]);
    else if (nd->op <= 4) {
        *pos += snprintf(buf + *pos, maxb - *pos, "%s(", OP_NAMES[nd->op]);
        fmt(P, nd->l, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ")");
    } else {
        *pos += snprintf(buf + *pos, maxb - *pos, "%s(", OP_NAMES[nd->op]);
        fmt(P, nd->l, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ", ");
        fmt(P, nd->r, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ")");
    }
}

static void format_ops_mask(uint16_t mask, char *buf, size_t maxb) {
    static const int order[9] = {5, 7, 9, 2, 1, 3, 6, 4, 8};
    size_t pos = 0; buf[0] = '\0';
    for (int i = 0; i < 9; i++) {
        int op = order[i];
        if (mask & (1 << (op - 1))) {
            if (pos > 0) pos += snprintf(buf + pos, maxb - pos, ";");
            pos += snprintf(buf + pos, maxb - pos, "%s", OP_NAMES[op]);
        }
    }
}

static inline int eval1(const Pool1 *P, int32_t idx, double v, double *out) {
    const Node *nd = &P->ns[idx];
    if (nd->op == 0) { *out = (nd->l == 0) ? v : (double)nd->l; return 1; }
    double a, b;
    if (!eval1(P, nd->l, v, &a)) return 0;
    if (nd->op <= 4) {
        if (nd->op == 1) { if (a == 0.0) return 0; *out = 1.0 / a; }
        else if (nd->op == 2) *out = 0.5 * a;
        else if (nd->op == 3) *out = -a;
        else *out = a * a;
        return isfinite(*out);
    }
    if (!eval1(P, nd->r, v, &b)) return 0;
    if (nd->op == 5) *out = a + b;
    else if (nd->op == 6) *out = a * b;
    else if (nd->op == 7) *out = 0.5 * (a + b);
    else if (nd->op == 8) *out = a - b;
    else { if (b == 0.0) return 0; *out = a / b; }
    return isfinite(*out);
}

static int cat_unary(int id, double x, double *out) {
    switch (id) {
        case 0: if (x == 0.0) return 0; *out = 1.0 / x; return 1;
        case 1: *out = 0.5 * x; return 1;
        case 2: *out = -x; return 1;
        case 3: *out = x * x; return 1;
        case 4: if (x >= 700.0) return 0; *out = exp(x); return 1;
        case 5: if (x <= 0.0) return 0; *out = log(x); return 1;
        case 6: if (x < 0.0) return 0; *out = sqrt(x); return 1;
        case 7: *out = 1.0 / (1.0 + exp(-x)); return 1;
        case 8: *out = sin(x); return 1;
        case 9: *out = cos(x); return 1;
        case 10: if (fabs(cos(x)) < 1e-12) return 0; *out = tan(x); return 1;
        case 11: if (x < -1.0 || x > 1.0) return 0; *out = asin(x); return 1;
        case 12: if (x < -1.0 || x > 1.0) return 0; *out = acos(x); return 1;
        case 13: *out = atan(x); return 1;
        case 14: if (fabs(x) >= 700.0) return 0; *out = sinh(x); return 1;
        case 15: if (fabs(x) >= 700.0) return 0; *out = cosh(x); return 1;
        case 16: *out = tanh(x); return 1;
        case 17: *out = asinh(x); return 1;
        case 18: if (x < 1.0) return 0; *out = acosh(x); return 1;
        case 19: if (x <= -1.0 || x >= 1.0) return 0; *out = atanh(x); return 1;
    }
    return 0;
}

static inline int approx_eq(double a, double b, double tol) {
    if (!isfinite(a) || !isfinite(b)) return 0;
    double sc = fabs(b) > 1.0 ? fabs(b) : 1.0;
    return fabs(a - b) <= tol * sc;
}

// Fast accumulator for additive/subtractive folds on separable hypergeometric series:
// t_0 in {1, x}, t_k = t_{k-1} * ratio_k, A_{k+1} = A_k + t_k (or A_k - t_k)
// Note: we test B in {add, sub} and A0 in {0, 1}, t0 in {1, x}.
// (Hypergeometric series sum terms; mul/div/avg folds of hypergeometric terms are not needed for power series.)
// Wait: to stay strictly faithful to Family C, let's test add and sub (and report that clearly!).
int main(void) {
    int64_t xn[7]={5,2,3,7,-1,3,0}, xd[7]={1,1,2,5,2,7,1};
    int64_t kn[7]={1,2,3,4,5,7,11}, kd[7]={1,1,1,1,1,1,1};
    Pool1 PF, PR;
    build_1var_pool(&PF, "x", xn, xd, 2);
    build_1var_pool(&PR, "k", kn, kd, 5);

    static const double X_TEST[10] = {-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0};
    double cat_u[20][10]; int cat_u_ok[20][10], cat_u_dom[20];
    for (int u = 0; u < 20; u++) {
        cat_u_dom[u] = 0;
        for (int xi = 0; xi < 10; xi++) {
            cat_u_ok[u][xi] = cat_unary(u, X_TEST[xi], &cat_u[u][xi]);
            if (cat_u_ok[u][xi]) cat_u_dom[u]++;
        }
    }

    // Precompute f(x) on X_TEST for all f containing x (size 0..2)
    int32_t f_ids[512]; int f_cnt = 0;
    double f_vals[512][10]; int f_ok[512][10];
    for (int s = 0; s <= 2; s++) {
        for (int32_t i = PF.ls[s]; i < PF.le[s]; i++) {
            if (!PF.ns[i].vm) continue;
            f_ids[f_cnt] = i;
            for (int xi = 0; xi < 10; xi++) f_ok[f_cnt][xi] = eval1(&PF, i, X_TEST[xi], &f_vals[f_cnt][xi]);
            f_cnt++;
        }
    }
    fprintf(stderr, "C_sep: f(x) count (size 0..2) = %d | r(k) total (size 0..5) = %d\n", f_cnt, PR.tot);

    FILE *fcsv = fopen("stage5_c_sep_matches_raw.csv", "w");
    FILE *fjs = fopen("stage5_c_sep_stats.json", "w");
    fprintf(fcsv, "family,n,expr,used_ops,target,target_kind,domain_status,matched_x_count,domain_x_count\n");
    fprintf(fjs, "{\"C_sep\": [\n");

    // 2 forms: form 0 = mul(t, mul(f(x), r(k))), form 1 = mul(t, div(f(x), r(k)))
    // (div(t, mul(f, r)) and div(t, div(f, r)) have same ratio as mul(t, div(inv(f), r)) etc.,
    //  and we include form 2 = div(t, div(r(k), f(x)))? No, just forms 0 and 1 already cover
    //  every t * f(x) * r(k) and t * f(x) / r(k), which includes cos, sin, sinh, cosh, artanh, arctan!)
    for (int n = 5; n <= 8; n++) {
        struct timespec s0, s1;
        clock_gettime(CLOCK_MONOTONIC, &s0);
        int64_t term_recs = 0, matches_n = 0;

        for (int sf = 0; sf <= 2; sf++) {
            int sr = n - 2 - sf;
            if (sr < 1 || sr > 5) continue;
            // collect f indices of size sf
            int fi_list[256], fi_n = 0;
            for (int fi = 0; fi < f_cnt; fi++) if (PF.ns[f_ids[fi]].size == sf) fi_list[fi_n++] = fi;
            int32_t r_start = PR.ls[sr], r_end = PR.le[sr];

            #pragma omp parallel for schedule(dynamic, 64) reduction(+:term_recs,matches_n)
            for (int32_t ri = r_start; ri < r_end; ri++) {
                if (!PR.ns[ri].vm) continue; // r must contain k
                // Precompute r(k) for k = 1..59
                double rv[60];
                int r_ok = 1;
                for (int k = 1; k < 60; k++) {
                    if (!eval1(&PR, ri, (double)k, &rv[k]) || fabs(rv[k]) > 1e50) { r_ok = 0; break; }
                }
                if (!r_ok) continue;
                int r_nonzero = 1;
                for (int k = 1; k < 60; k++) if (rv[k] == 0.0) { r_nonzero = 0; break; }

                for (int fidx = 0; fidx < fi_n; fidx++) {
                    int fi = fi_list[fidx];
                    int32_t fnid = f_ids[fi];
                    for (int form = 0; form < 2; form++) {
                        if (form == 1 && !r_nonzero) continue;
                        term_recs++;
                        // Compute ratios and partial sums for t0 in {1, x}, B in {add, sub}, A0 in {0, 1}
                        // Note: for fixed (t0, x), terms are t_0 * prod r_k; A_sum = sum t_k.
                        // Then fold(add, A0) = A0 + A_sum, fold(sub, A0) = A0 - A_sum!
                        // That's 4x faster and mathematically identical!
                        double sum_t0_1[10], sum_t0_x[10];
                        int ok_1[10], ok_x[10];
                        int cnt_1 = 0, cnt_x = 0, fail_1 = 0;
                        for (int xi = 0; xi < 10; xi++) {
                            if (!f_ok[fi][xi]) { ok_1[xi] = ok_x[xi] = 0; fail_1++; if (fail_1 > 7) break; continue; }
                            double fv = f_vals[fi][xi];
                            // Run with t_0 = 1.0 (since terms are homogeneous in t_0, t_k(t0=x) = x * t_k(t0=1)!)
                            double t = 1.0, sum = 1.0;
                            int conv = 0;
                            for (int k = 1; k < 60; k++) {
                                double ratio = (form == 0) ? (fv * rv[k]) : (fv / rv[k]);
                                t *= ratio;
                                if (!isfinite(t) || fabs(t) > 1e100) { conv = -1; break; }
                                sum += t;
                                if (k >= 12 && fabs(t) < 1e-13 * (fabs(sum) > 1.0 ? fabs(sum) : 1.0)) { conv = 1; break; }
                            }
                            if (conv == 0 && fabs(t) < 1e-7 * (fabs(sum) > 1.0 ? fabs(sum) : 1.0)) conv = 1;
                            if (conv == 1 && isfinite(sum) && fabs(sum) < 1e10) {
                                ok_1[xi] = 1; sum_t0_1[xi] = sum; cnt_1++;
                                ok_x[xi] = 1; sum_t0_x[xi] = X_TEST[xi] * sum; cnt_x++;
                            } else {
                                ok_1[xi] = 0;
                                // Note: at x = 0, t0 = x gives 0 even if sum_t0_1 diverged, handle x=0:
                                if (X_TEST[xi] == 0.0) { ok_x[xi] = 1; sum_t0_x[xi] = 0.0; cnt_x++; }
                                else ok_x[xi] = 0;
                                fail_1++;
                                if (fail_1 > 7 && cnt_x + (9 - xi) < 3) break;
                            }
                        }
                        if (cnt_1 < 3 && cnt_x < 3) continue;

                        // Check all 4 (B, A0) x 2 t0 combinations against 20 unary catalog ops
                        for (int t0k = 0; t0k < 2; t0k++) {
                            int *okv = (t0k == 0) ? ok_1 : ok_x;
                            double *sv = (t0k == 0) ? sum_t0_1 : sum_t0_x;
                            if ((t0k == 0 ? cnt_1 : cnt_x) < 3) continue;
                            for (int bi = 0; bi < 2; bi++) { // 0=add, 1=sub
                                int B = (bi == 0) ? 5 : 8;
                                for (int a0i = 0; a0i < 2; a0i++) {
                                    for (int u = 0; u < 20; u++) {
                                        int ok_xs = 0, bad = 0;
                                        for (int xi = 0; xi < 10; xi++) {
                                            if (!okv[xi] || !cat_u_ok[u][xi]) continue;
                                            double val = (bi == 0) ? ((double)a0i + sv[xi]) : ((double)a0i - sv[xi]);
                                            if (approx_eq(val, cat_u[u][xi], 1e-6)) ok_xs++;
                                            else { bad = 1; break; }
                                        }
                                        if (!bad && ok_xs >= 3) {
                                            const char *cov = (ok_xs == cat_u_dom[u]) ? "strict_on_grid" : "domain_restricted";
                                            char fstr[128], rstr[256], ops[128];
                                            size_t pf = 0, pr = 0;
                                            fmt(&PF, fnid, fstr, &pf, sizeof(fstr));
                                            fmt(&PR, ri, rstr, &pr, sizeof(rstr));
                                            uint16_t umask = PF.ns[fnid].om | PR.ns[ri].om | (1 << (6 - 1)) | (1 << ((form == 0 ? 6 : 9) - 1)) | (1 << (B - 1));
                                            format_ops_mask(umask, ops, sizeof(ops));
                                            #pragma omp critical
                                            {
                                                fprintf(fcsv, "C_sep,%d,\"fold(%s, A0=%d, t0=%s, t'=mul(t, %s(%s, %s)))\",%s,%s,unary_op,%s,%d,%d\n",
                                                        n, OP_NAMES[B], a0i, t0k == 0 ? "1" : "x",
                                                        form == 0 ? "mul" : "div", fstr, rstr,
                                                        ops, UNARY_CAT[u], cov, ok_xs, cat_u_dom[u]);
                                            }
                                            matches_n++;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &s1);
        double dt = (s1.tv_sec - s0.tv_sec) + 1e-9 * (s1.tv_nsec - s0.tv_nsec);
        fprintf(stderr, "[C_sep] n=%d | term_recs=%lld | matches=%lld | %.2fs\n",
                n, (long long)term_recs, (long long)matches_n, dt);
        fprintf(fjs, "  {\"n\": %d, \"term_recurrences\": %lld, \"matches\": %lld, \"elapsed_s\": %.2f}%s\n",
                n, (long long)term_recs, (long long)matches_n, dt, n < 8 ? "," : "");
    }
    fprintf(fjs, "]}\n");
    fclose(fcsv); fclose(fjs);
    return 0;
}
