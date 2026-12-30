/*
 * Stage 5 — Complete Unrestricted Family C at n = 5 (streaming s = 5).
 *
 * Builds exact pools for s = 0..4 (655,086 nodes, ~85 MB), then streams every
 * s = 5 combination over the 9 rational operators (commutative normalization +
 * exact 128-bit double-61-bit-prime fingerprint hash deduplication), and
 * evaluates every distinct s = 5 term recurrence across X_TEST on 4 cores.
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
typedef struct { uint8_t op, vm; uint16_t om; int32_t l, r; } CompactCand;

static inline void hash128(const FP *f, uint64_t *h1, uint64_t *h2) {
    uint64_t a = 14695981039346656037ULL, b = 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < GPTS; i++) {
        a ^= f->v1[i]; a *= 1099511628211ULL;
        a ^= f->v2[i]; a *= 1099511628211ULL;
        b ^= (f->v1[i] * 0xbf58476d1ce4e5b9ULL); b = (b << 27) | (b >> 37);
        b ^= (f->v2[i] * 0x94d049bb133111ebULL); b = (b << 31) | (b >> 33);
    }
    *h1 = a ? a : 1;
    *h2 = b ? b : 1;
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

// Fixed-size 128-bit hash set (2^25 = 33,554,432 slots = 512 MB)
#define HSET_BITS 25
#define HSET_CAP (1ULL << HSET_BITS)
#define HSET_MASK (HSET_CAP - 1)
typedef struct { uint64_t h1, h2; } HSlot;

static int hset_insert(HSlot *tab, uint64_t h1, uint64_t h2) {
    size_t pos = h1 & HSET_MASK;
    while (tab[pos].h1) {
        if (tab[pos].h1 == h1 && tab[pos].h2 == h2) return 0;
        pos = (pos + 1) & HSET_MASK;
    }
    tab[pos].h1 = h1;
    tab[pos].h2 = h2;
    return 1;
}

static const char *LEAF_NAMES[5] = {"t", "k", "x", "1", "2"};

static void fmt_node(const Node *ns, int32_t idx, char *buf, size_t *pos, size_t maxb) {
    const Node *nd = &ns[idx];
    if (nd->op == 0) *pos += snprintf(buf + *pos, maxb - *pos, "%s", LEAF_NAMES[nd->l]);
    else if (nd->op <= 4) {
        *pos += snprintf(buf + *pos, maxb - *pos, "%s(", OP_NAMES[nd->op]);
        fmt_node(ns, nd->l, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ")");
    } else {
        *pos += snprintf(buf + *pos, maxb - *pos, "%s(", OP_NAMES[nd->op]);
        fmt_node(ns, nd->l, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ", ");
        fmt_node(ns, nd->r, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ")");
    }
}

static void fmt_cand(const Node *ns, const CompactCand *c, char *buf, size_t maxb) {
    size_t pos = 0;
    if (c->op <= 4) {
        pos += snprintf(buf + pos, maxb - pos, "%s(", OP_NAMES[c->op]);
        fmt_node(ns, c->l, buf, &pos, maxb);
        pos += snprintf(buf + pos, maxb - pos, ")");
    } else {
        pos += snprintf(buf + pos, maxb - pos, "%s(", OP_NAMES[c->op]);
        fmt_node(ns, c->l, buf, &pos, maxb);
        pos += snprintf(buf + pos, maxb - pos, ", ");
        fmt_node(ns, c->r, buf, &pos, maxb);
        pos += snprintf(buf + pos, maxb - pos, ")");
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

static inline int eval_flt(const Node *ns, int32_t idx, const double *env, double *out) {
    const Node *nd = &ns[idx];
    if (nd->op == 0) { *out = env[nd->l]; return 1; }
    double a, b;
    if (!eval_flt(ns, nd->l, env, &a)) return 0;
    if (nd->op <= 4) {
        if (nd->op == 1) { if (a == 0.0) return 0; *out = 1.0 / a; }
        else if (nd->op == 2) *out = 0.5 * a;
        else if (nd->op == 3) *out = -a;
        else *out = a * a;
        return isfinite(*out);
    }
    if (!eval_flt(ns, nd->r, env, &b)) return 0;
    if (nd->op == 5) *out = a + b;
    else if (nd->op == 6) *out = a * b;
    else if (nd->op == 7) *out = 0.5 * (a + b);
    else if (nd->op == 8) *out = a - b;
    else { if (b == 0.0) return 0; *out = a / b; }
    return isfinite(*out);
}

static inline int eval_cand_flt(const Node *ns, const CompactCand *c, const double *env, double *out) {
    double a, b;
    if (!eval_flt(ns, c->l, env, &a)) return 0;
    if (c->op <= 4) {
        if (c->op == 1) { if (a == 0.0) return 0; *out = 1.0 / a; }
        else if (c->op == 2) *out = 0.5 * a;
        else if (c->op == 3) *out = -a;
        else *out = a * a;
        return isfinite(*out);
    }
    if (!eval_flt(ns, c->r, env, &b)) return 0;
    if (c->op == 5) *out = a + b;
    else if (c->op == 6) *out = a * b;
    else if (c->op == 7) *out = 0.5 * (a + b);
    else if (c->op == 8) *out = a - b;
    else { if (b == 0.0) return 0; *out = a / b; }
    return isfinite(*out);
}

static inline int eval_bin_flt(int op, double a, double b, double *out) {
    if (op == 5) *out = a + b;
    else if (op == 6) *out = a * b;
    else if (op == 7) *out = 0.5 * (a + b);
    else if (op == 8) *out = a - b;
    else { if (b == 0.0) return 0; *out = a / b; }
    return isfinite(*out);
}

static int gen_terms(const Node *ns, const CompactCand *c, double t0, double x, int N, double *terms) {
    terms[0] = t0; double tf = t0;
    for (int k = 1; k < N; k++) {
        double env[5] = {tf, (double)k, x, 1.0, 2.0};
        double nf;
        if (!eval_cand_flt(ns, c, env, &nf) || fabs(nf) > 1e100) return 0;
        terms[k] = nf; tf = nf;
    }
    return 1;
}

static int fold_classify(int B, double A0, const double *terms, int N, double *lim) {
    double A = A0, seq[135]; seq[0] = A;
    for (int k = 0; k < N; k++) {
        double nxt;
        if (!eval_bin_flt(B, A, terms[k], &nxt) || fabs(nxt) > 1e100) return 0;
        A = nxt; seq[k + 1] = A;
    }
    int len = N + 1;
    if (fabs(A) > 1e10) return 0;
    int is_const = (len >= 10 && fabs(seq[3] - seq[2]) < 1e-14);
    if (is_const) for (int k = 1; k <= 5; k++) if (fabs(seq[len-1] - seq[len-1-k]) >= 1e-14) { is_const = 0; break; }
    if (is_const) { *lim = A; return 1; }
    for (int per = 2; per <= 4; per++) {
        if (len >= 20 && fabs(seq[len-1] - seq[len-2]) > 1e-7) {
            int ok = 1;
            for (int k = 0; k < per * 2; k++) if (fabs(seq[len-1-k] - seq[len-1-k-per]) >= 1e-10) { ok = 0; break; }
            if (ok) return 0;
        }
    }
    double tail_max = 0.0, t0 = fabs(seq[len-5] - seq[len-6]), t4 = fabs(seq[len-1] - seq[len-2]);
    for (int k = len - 5; k < len; k++) { double d = fabs(seq[k] - seq[k-1]); if (d > tail_max) tail_max = d; }
    if (tail_max < 1e-8) { *lim = A; return 1; }
    if (t4 < 0.99 * t0 && tail_max < 1e-2) { *lim = A; return 2; }
    return 0;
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

static const double X_TEST[10] = {-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0};
static double cat_u[20][10];
static int cat_u_ok[20][10], cat_u_dom[20];
static FILE *fcsv = NULL;
static int64_t g_matches = 0, g_inst = 0;

static void eval_batch(const Node *ns, const CompactCand *batch, size_t cnt) {
    int64_t loc_m = 0, loc_i = 0;
    #pragma omp parallel for schedule(dynamic, 128) reduction(+:loc_m,loc_i)
    for (size_t bi = 0; bi < cnt; bi++) {
        const CompactCand *c = &batch[bi];
        if (!(c->vm & 3)) continue;
        int has_x = (c->vm & 4) != 0;
        if (!has_x) {
            loc_i += 10;
            double terms[85];
            if (!gen_terms(ns, c, 1.0, 0.5, 80, terms)) continue;
            for (int B = 5; B <= 9; B++) for (int a0i = 0; a0i < 2; a0i++) {
                double lv;
                if (!fold_classify(B, (double)a0i, terms, 80, &lv)) continue;
                const char *cnames[2] = {"e", "pi"};
                const double cvals[2] = {M_E, M_PI};
                for (int ci = 0; ci < 2; ci++) {
                    if (approx_eq(lv, cvals[ci], 1e-6)) {
                        char gstr[512], ops[128];
                        fmt_cand(ns, c, gstr, sizeof(gstr));
                        format_ops_mask(c->om | (1 << (B - 1)), ops, sizeof(ops));
                        #pragma omp critical
                        { fprintf(fcsv, "C_accum_rec,5,\"fold(%s, A0=%d, t0=1, t'=%s)\",%s,%s,constant,constant,1,1\n",
                                  OP_NAMES[B], a0i, gstr, ops, cnames[ci]); }
                        loc_m++;
                    }
                }
            }
            continue;
        }
        loc_i += 20;
        for (int t0k = 0; t0k < 2; t0k++) {
            double terms[10][50]; int t_ok[10], ok_t = 0, fail_t = 0;
            for (int xi = 0; xi < 10; xi++) {
                double t0v = (t0k == 0) ? 1.0 : X_TEST[xi];
                t_ok[xi] = gen_terms(ns, c, t0v, X_TEST[xi], 48, terms[xi]);
                if (t_ok[xi]) ok_t++; else { fail_t++; if (fail_t > 7) break; }
            }
            if (ok_t < 3) continue;
            for (int B = 5; B <= 9; B++) for (int a0i = 0; a0i < 2; a0i++) {
                double x_lim[10]; int x_ok[10], ok_x = 0, fail_x = 0;
                for (int xi = 0; xi < 10; xi++) {
                    if (!t_ok[xi]) { x_ok[xi] = 0; fail_x++; if (fail_x > 7) break; continue; }
                    int fc = fold_classify(B, (double)a0i, terms[xi], 48, &x_lim[xi]);
                    if (fc == 2) {
                        double tlong[125]; double t0v = (t0k == 0) ? 1.0 : X_TEST[xi];
                        if (gen_terms(ns, c, t0v, X_TEST[xi], 120, tlong))
                            fc = fold_classify(B, (double)a0i, tlong, 120, &x_lim[xi]);
                    }
                    x_ok[xi] = (fc > 0);
                    if (x_ok[xi]) ok_x++; else { fail_x++; if (fail_x > 7) break; }
                }
                if (ok_x < 3) continue;
                for (int u = 0; u < 20; u++) {
                    int ok_xs = 0, bad = 0;
                    for (int xi = 0; xi < 10; xi++) {
                        if (!x_ok[xi] || !cat_u_ok[u][xi]) continue;
                        if (approx_eq(x_lim[xi], cat_u[u][xi], 1e-6)) ok_xs++;
                        else { bad = 1; break; }
                    }
                    if (!bad && ok_xs >= 3) {
                        // Only write non-rational targets OR non-self targets? Write non-rational + summary!
                        // Actually, to keep CSV compact (avoid millions of minus/half), write ALL non-rational targets
                        // plus first few of rational targets? Better: write ALL non-self matches for targets outside
                        // {minus, half, inv, sqr} AND count rational ones! Wait: let's write ALL non-rational targets
                        // AND any match where target is NOT in {minus, half, inv, sqr} (and count all targets).
                        // Even better: count all targets, and write every match for targets not in {minus, half}
                        // (minus/half at n=5 would be tens of thousands of trivial folds, already solved at n=2..3).
                        if (u >= 4) { // non-rational targets: exp, ln, sqrt, sigma, trig, hyp, inv_trig, inv_hyp
                            const char *cov = (ok_xs == cat_u_dom[u]) ? "strict_on_grid" : "domain_restricted";
                            char gstr[512], ops[128];
                            fmt_cand(ns, c, gstr, sizeof(gstr));
                            format_ops_mask(c->om | (1 << (B - 1)), ops, sizeof(ops));
                            #pragma omp critical
                            { fprintf(fcsv, "C_accum_rec,5,\"fold(%s, A0=%d, t0=%s, t'=%s)\",%s,%s,unary_op,%s,%d,%d\n",
                                      OP_NAMES[B], a0i, t0k == 0 ? "1" : "x", gstr, ops, UNARY_CAT[u], cov, ok_xs, cat_u_dom[u]); }
                        }
                        loc_m++;
                    }
                }
            }
        }
    }
    g_matches += loc_m;
    g_inst += loc_i;
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int u = 0; u < 20; u++) {
        cat_u_dom[u] = 0;
        for (int xi = 0; xi < 10; xi++) {
            cat_u_ok[u][xi] = cat_unary(u, X_TEST[xi], &cat_u[u][xi]);
            if (cat_u_ok[u][xi]) cat_u_dom[u]++;
        }
    }
    int64_t tn[7]={2,3,1,-1,5,7,1}, td[7]={1,1,2,3,3,2,1};
    int64_t kn[7]={3,5,4,2,7,1,2}, kd[7]={1,1,1,1,1,1,1};
    int64_t xn[7]={5,2,3,7,-1,3,0}, xd[7]={1,1,2,5,2,7,1};
    FP leaves[5];
    for (int i = 0; i < 7; i++) {
        leaves[0].v1[i] = frac_mod(tn[i], td[i], P1); leaves[0].v2[i] = frac_mod(tn[i], td[i], P2);
        leaves[1].v1[i] = frac_mod(kn[i], kd[i], P1); leaves[1].v2[i] = frac_mod(kn[i], kd[i], P2);
        leaves[2].v1[i] = frac_mod(xn[i], xd[i], P1); leaves[2].v2[i] = frac_mod(xn[i], xd[i], P2);
        leaves[3].v1[i] = 1; leaves[3].v2[i] = 1;
        leaves[4].v1[i] = 2; leaves[4].v2[i] = 2;
    }
    const uint8_t vms[5] = {1, 2, 4, 0, 0};

    HSlot *hset = (HSlot *)calloc(HSET_CAP, sizeof(HSlot));
    size_t cap = 1 << 20; Node *ns = malloc(cap * sizeof(Node));
    int32_t ls[6], le[6], tot = 0;
    ls[0] = 0;
    for (int i = 0; i < 5; i++) {
        uint64_t h1, h2; hash128(&leaves[i], &h1, &h2);
        if (hset_insert(hset, h1, h2)) {
            Node nd = {0, 0, vms[i], 0, i, -1, leaves[i]};
            ns[tot++] = nd;
        }
    }
    le[0] = tot;
    for (int s = 1; s <= 4; s++) {
        ls[s] = tot;
        for (int32_t i = ls[s-1]; i < le[s-1]; i++) for (int u = 1; u <= 4; u++) {
            FP f; if (!eu(u, &ns[i].fp, &f)) continue;
            uint64_t h1, h2; hash128(&f, &h1, &h2);
            if (hset_insert(hset, h1, h2)) {
                if ((size_t)tot >= cap) { cap *= 2; ns = realloc(ns, cap * sizeof(Node)); }
                Node nd = {(uint8_t)u, (uint8_t)s, ns[i].vm, (uint16_t)(ns[i].om | (1<<(u-1))), i, -1, f};
                ns[tot++] = nd;
            }
        }
        for (int l = 0; l < s; l++) {
            int r = s - 1 - l;
            for (int32_t i = ls[l]; i < le[l]; i++) for (int32_t j = ls[r]; j < le[r]; j++) for (int b = 5; b <= 9; b++) {
                if (b <= 7 && (l > r || (l == r && i > j))) continue;
                FP f; if (!eb(b, &ns[i].fp, &ns[j].fp, &f)) continue;
                uint64_t h1, h2; hash128(&f, &h1, &h2);
                if (hset_insert(hset, h1, h2)) {
                    if ((size_t)tot >= cap) { cap *= 2; ns = realloc(ns, cap * sizeof(Node)); }
                    Node nd = {(uint8_t)b, (uint8_t)s, (uint8_t)(ns[i].vm | ns[j].vm),
                               (uint16_t)(ns[i].om | ns[j].om | (1<<(b-1))), i, j, f};
                    ns[tot++] = nd;
                }
            }
        }
        le[s] = tot;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    fprintf(stderr, "Built s=0..4 (%d nodes) in %.2fs. Streaming s=5...\n", tot, (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec));

    fcsv = fopen("stage5_c_n5_complete_nonrat_matches.csv", "w");
    fprintf(fcsv, "family,n,expr,used_ops,target,target_kind,domain_status,matched_x_count,domain_x_count\n");

    const size_t BMAX = 200000;
    CompactCand *batch = malloc(BMAX * sizeof(CompactCand));
    size_t bcnt = 0;
    uint64_t raw5 = 0, dist5 = 0, trec5 = 0;

    // 1. Unary on s=4
    for (int32_t i = ls[4]; i < le[4]; i++) for (int u = 1; u <= 4; u++) {
        raw5++; FP f; if (!eu(u, &ns[i].fp, &f)) continue;
        uint64_t h1, h2; hash128(&f, &h1, &h2);
        if (hset_insert(hset, h1, h2)) {
            dist5++;
            if (ns[i].vm & 3) {
                trec5++;
                batch[bcnt++] = (CompactCand){(uint8_t)u, ns[i].vm, (uint16_t)(ns[i].om | (1<<(u-1))), i, -1};
                if (bcnt == BMAX) { eval_batch(ns, batch, bcnt); bcnt = 0; }
            }
        }
    }
    // 2. Binary (l, 4-l) for l = 0..4
    for (int l = 0; l < 5; l++) {
        int r = 4 - l;
        for (int32_t i = ls[l]; i < le[l]; i++) for (int32_t j = ls[r]; j < le[r]; j++) for (int b = 5; b <= 9; b++) {
            if (b <= 7 && (l > r || (l == r && i > j))) continue;
            raw5++; FP f; if (!eb(b, &ns[i].fp, &ns[j].fp, &f)) continue;
            uint64_t h1, h2; hash128(&f, &h1, &h2);
            if (hset_insert(hset, h1, h2)) {
                dist5++;
                uint8_t vm = ns[i].vm | ns[j].vm;
                if (vm & 3) {
                    trec5++;
                    batch[bcnt++] = (CompactCand){(uint8_t)b, vm, (uint16_t)(ns[i].om | ns[j].om | (1<<(b-1))), i, j};
                    if (bcnt == BMAX) { eval_batch(ns, batch, bcnt); bcnt = 0; }
                }
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        fprintf(stderr, "  after (l=%d,r=%d): raw=%llu dist=%llu trec=%llu matches=%lld elapsed=%.1fs\n",
                l, r, (unsigned long long)raw5, (unsigned long long)dist5, (unsigned long long)trec5,
                (long long)g_matches, (t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec));
        fflush(stderr);
    }
    if (bcnt) eval_batch(ns, batch, bcnt);
    fclose(fcsv);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    FILE *fjs = fopen("stage5_c_n5_complete_stats.json", "w");
    fprintf(fjs, "{\"n\": 5, \"raw\": %llu, \"distinct\": %llu, \"term_recurrences\": %llu, \"instances\": %lld, \"total_matches\": %lld, \"elapsed_s\": %.2f}\n",
            (unsigned long long)raw5, (unsigned long long)dist5, (unsigned long long)trec5, (long long)g_inst, (long long)g_matches, dt);
    fclose(fjs);
    fprintf(stderr, "DONE C_accum_rec n=5 COMPLETE: raw=%llu dist=%llu trec=%llu inst=%lld matches=%lld in %.2fs\n",
            (unsigned long long)raw5, (unsigned long long)dist5, (unsigned long long)trec5, (long long)g_inst, (long long)g_matches, dt);
    return 0;
}
