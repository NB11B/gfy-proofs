/*
 * Recheck Family C complete grammar (n = 1..5) specifically for {exp, ln, sin, cos}
 * under RELAXED slow-convergence and matching rules:
 *   - N = 48 initially, refined to N = 400 if slowly contracting (fc == 2)
 *   - A point that is still only slowly contracting (fc == 2) NEVER sets bad = 1
 *     (preventing a slow boundary point like x = 2 in Mercator ln from killing
 *     a genuine match on interior points!)
 *   - Tightly converged points (fc == 1) use tol = 1e-6; slow points (fc == 2)
 *     use tol = 1e-3 if they match, and are ignored (not bad) if they don't.
 *   - Also checks if any candidate has >= 3 matches with tol = 1e-5.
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
#define HSET_BITS 25
#define HSET_CAP (1ULL << HSET_BITS)
#define HSET_MASK (HSET_CAP - 1)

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
static const char *LN[5] = {"t","k","x","1","2"};
static const char *TN[4] = {"exp","ln","sin","cos"};

typedef struct { uint64_t v1[GPTS], v2[GPTS]; } FP;
typedef struct { uint8_t op, sz, vm; uint16_t om; int32_t l, r; FP fp; } Node;
typedef struct { uint8_t op, vm; uint16_t om; int32_t l, r; } CC;
typedef struct { uint64_t h1, h2; } HSlot;

static inline void hash128(const FP *f, uint64_t *o1, uint64_t *o2) {
    uint64_t a = 14695981039346656037ULL, b = 1099511628211ULL ^ 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < GPTS; i++) {
        a ^= f->v1[i]; a *= 1099511628211ULL; a ^= f->v2[i]; a *= 1099511628211ULL;
        b ^= f->v2[i] + 0x9e3779b97f4a7c15ULL + (b << 6) + (b >> 2);
        b ^= f->v1[i] + 0x517cc1b727220a95ULL + (b << 6) + (b >> 2);
    }
    *o1 = a ? a : 1; *o2 = b ? b : 1;
}
static inline int hset_insert(HSlot *ht, uint64_t h1, uint64_t h2) {
    uint64_t pos = h1 & HSET_MASK;
    while (ht[pos].h1) { if (ht[pos].h1 == h1 && ht[pos].h2 == h2) return 0; pos = (pos + 1) & HSET_MASK; }
    ht[pos].h1 = h1; ht[pos].h2 = h2; return 1;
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
static int eval_c(const Node *ns, const CC *c, const double *env, double *out) {
    double a, b;
    if (!eval_n(ns, c->l, env, &a)) return 0;
    if (c->op <= 4) {
        if (c->op == 1) { if (a == 0.0) return 0; *out = 1.0 / a; }
        else if (c->op == 2) *out = 0.5 * a;
        else if (c->op == 3) *out = -a;
        else *out = a * a;
        return isfinite(*out);
    }
    if (!eval_n(ns, c->r, env, &b)) return 0;
    if (c->op == 5) *out = a + b;
    else if (c->op == 6) *out = a * b;
    else if (c->op == 7) *out = 0.5 * (a + b);
    else if (c->op == 8) *out = a - b;
    else { if (b == 0.0) return 0; *out = a / b; }
    return isfinite(*out);
}
static inline int eval_b(int op, double a, double b, double *out) {
    if (op == 5) *out = a + b;
    else if (op == 6) *out = a * b;
    else if (op == 7) *out = 0.5 * (a + b);
    else if (op == 8) *out = a - b;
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
static void fmt_c(const Node *ns, const CC *c, char *buf, size_t cap) {
    size_t pos = 0;
    pos += snprintf(buf + pos, cap - pos, "%s(", OPN[c->op]);
    fmt_n(ns, c->l, buf, &pos, cap);
    if (c->op >= 5) { pos += snprintf(buf + pos, cap - pos, ", "); fmt_n(ns, c->r, buf, &pos, cap); }
    pos += snprintf(buf + pos, cap - pos, ")");
}

static int gen_terms(const Node *ns, const CC *c, double t0, double x, int N, double *terms) {
    terms[0] = t0; double tf = t0;
    for (int k = 1; k < N; k++) {
        double env[5] = {tf, (double)k, x, 1.0, 2.0};
        double nf;
        if (!eval_c(ns, c, env, &nf) || fabs(nf) > 1e100) return 0;
        terms[k] = nf; tf = nf;
    }
    return 1;
}

static int fold_cls(int B, double A0, const double *terms, int N, double *lim) {
    double A = A0, last6[6];
    for (int k = 0; k < N; k++) {
        double nxt;
        if (!eval_b(B, A, terms[k], &nxt) || fabs(nxt) > 1e100) return 0;
        A = nxt;
        if (k >= N - 6) last6[k - (N - 6)] = A;
    }
    if (fabs(A) > 1e10) return 0;
    double tmax = 0.0;
    for (int i = 1; i < 6; i++) { double d = fabs(last6[i] - last6[i-1]); if (d > tmax) tmax = d; }
    if (tmax < 1e-8) { *lim = A; return 1; }
    double d0 = fabs(last6[1] - last6[0]), d4 = fabs(last6[5] - last6[4]);
    if (d4 < 0.995 * d0 && tmax < 5e-2) { *lim = A; return 2; }
    return 0;
}

static inline int approx_eq(double a, double b, double tol) {
    if (!isfinite(a) || !isfinite(b)) return 0;
    double sc = fabs(b) > 1.0 ? fabs(b) : 1.0;
    return fabs(a - b) <= tol * sc;
}

static const double X_TEST[10] = {-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0};
static double tv[4][10];
static int tok[4][10];
static FILE *fcsv = NULL;
static int64_t g_matches = 0;

static void eval_batch(const Node *ns, const CC *batch, size_t cnt, int cur_n, int check_exp) {
    int64_t loc_m = 0;
    int u_start = check_exp ? 0 : 1; // skip exp at n=5 (already found at n=2,3)
    #pragma omp parallel for schedule(dynamic, 128) reduction(+:loc_m)
    for (size_t bi = 0; bi < cnt; bi++) {
        const CC *c = &batch[bi];
        if ((c->vm & 4) == 0 || (c->vm & 3) == 0) continue; // must use x and (t or k)
        for (int t0k = 0; t0k < 2; t0k++) {
            double terms[10][50]; int t_ok[10], ok_t = 0, fail_t = 0;
            for (int xi = 0; xi < 10; xi++) {
                double t0v = t0k == 0 ? 1.0 : X_TEST[xi];
                t_ok[xi] = gen_terms(ns, c, t0v, X_TEST[xi], 48, terms[xi]);
                if (t_ok[xi]) ok_t++; else { fail_t++; if (fail_t > 7) break; }
            }
            if (ok_t < 3) continue;
            for (int B = 5; B <= 9; B++) for (int a0i = 0; a0i < 2; a0i++) {
                double x_lim[10]; int x_fc[10], ok_x = 0, fail_x = 0;
                for (int xi = 0; xi < 10; xi++) {
                    if (!t_ok[xi]) { x_fc[xi] = 0; fail_x++; if (fail_x > 7) break; continue; }
                    int fc = fold_cls(B, (double)a0i, terms[xi], 48, &x_lim[xi]);
                    if (fc == 2) {
                        double tlong[405]; double t0v = t0k == 0 ? 1.0 : X_TEST[xi];
                        if (gen_terms(ns, c, t0v, X_TEST[xi], 400, tlong))
                            fc = fold_cls(B, (double)a0i, tlong, 400, &x_lim[xi]);
                    }
                    x_fc[xi] = fc;
                    if (fc > 0) ok_x++; else { fail_x++; if (fail_x > 7) break; }
                }
                if (ok_x < 3) continue;
                for (int u = u_start; u < 4; u++) {
                    int ok_xs = 0, slow_xs = 0, bad = 0;
                    for (int xi = 0; xi < 10; xi++) {
                        if (x_fc[xi] == 0 || !tok[u][xi]) continue;
                        if (x_fc[xi] == 1) {
                            if (approx_eq(x_lim[xi], tv[u][xi], 1e-5)) ok_xs++;
                            else { bad = 1; break; }
                        } else {
                            // fc == 2: slow tail; do NOT trigger bad=1!
                            if (approx_eq(x_lim[xi], tv[u][xi], 1e-3)) slow_xs++;
                        }
                    }
                    if (!bad && ok_xs + slow_xs >= 3 && ok_xs >= 2) {
                        char gstr[512]; fmt_c(ns, c, gstr, sizeof(gstr));
                        #pragma omp critical
                        {
                            fprintf(fcsv, "%d,%s,\"fold(%s, A0=%d, t0=%s, t'=%s)\",%d,%d\n",
                                    cur_n, TN[u], OPN[B], a0i, t0k ? "x" : "1", gstr, ok_xs, slow_xs);
                        }
                        loc_m++;
                    }
                }
            }
        }
    }
    g_matches += loc_m;
}

int main(int argc, char **argv) {
    int max_n = argc > 1 ? atoi(argv[1]) : 4;
    struct timespec s0, s1; clock_gettime(CLOCK_MONOTONIC, &s0);
    for (int xi = 0; xi < 10; xi++) {
        double x = X_TEST[xi];
        tv[0][xi] = exp(x); tok[0][xi] = 1;
        tok[1][xi] = (x > 0.0); if (tok[1][xi]) tv[1][xi] = log(x);
        tv[2][xi] = sin(x); tok[2][xi] = 1;
        tv[3][xi] = cos(x); tok[3][xi] = 1;
    }

    int64_t tn[7]={2,3,1,-1,5,7,1}, td[7]={1,1,2,3,3,2,1};
    int64_t kn[7]={3,5,4,2,7,1,2}, kd[7]={1,1,1,1,1,1,1};
    int64_t xn[7]={5,2,3,7,-1,3,0}, xd[7]={1,1,2,5,2,7,1};
    FP lfs[5];
    for (int i = 0; i < 7; i++) {
        lfs[0].v1[i] = frac_mod(tn[i], td[i], P1); lfs[0].v2[i] = frac_mod(tn[i], td[i], P2);
        lfs[1].v1[i] = frac_mod(kn[i], kd[i], P1); lfs[1].v2[i] = frac_mod(kn[i], kd[i], P2);
        lfs[2].v1[i] = frac_mod(xn[i], xd[i], P1); lfs[2].v2[i] = frac_mod(xn[i], xd[i], P2);
        lfs[3].v1[i] = 1; lfs[3].v2[i] = 1; lfs[4].v1[i] = 2; lfs[4].v2[i] = 2;
    }
    const uint8_t vms[5] = {1, 2, 4, 0, 0};

    HSlot *ht = calloc(HSET_CAP, sizeof(HSlot));
    size_t cap = 1 << 20; Node *ns = malloc(cap * sizeof(Node));
    int32_t ls[7], le[7], tot = 0;
    ls[0] = 0;
    for (int i = 0; i < 5; i++) {
        uint64_t h1, h2; hash128(&lfs[i], &h1, &h2);
        if (hset_insert(ht, h1, h2)) { Node nd = {0, 0, vms[i], 0, i, -1, lfs[i]}; ns[tot++] = nd; }
    }
    le[0] = tot;

    fcsv = fopen(max_n == 5 ? "recheck_c_n5_slow.csv" : "recheck_c_n1_4_slow.csv", "w");
    fprintf(fcsv, "n,target,expr,fast_matches,slow_matches\n");

    size_t bcap = 1 << 18, bcnt = 0;
    CC *batch = malloc(bcap * sizeof(CC));

    for (int s = 1; s <= max_n; s++) {
        int store = (s < max_n);
        ls[s] = tot;
        int64_t scands = 0;
        for (int32_t i = ls[s-1]; i < le[s-1]; i++) for (int u = 1; u <= 4; u++) {
            FP f; if (!eu(u, &ns[i].fp, &f)) continue;
            uint64_t h1, h2; hash128(&f, &h1, &h2);
            if (!hset_insert(ht, h1, h2)) continue;
            if (store) {
                if ((size_t)tot >= cap) { cap *= 2; ns = realloc(ns, cap * sizeof(Node)); }
                Node nd = {(uint8_t)u, (uint8_t)s, ns[i].vm, (uint16_t)(ns[i].om | (1<<(u-1))), i, -1, f};
                ns[tot++] = nd;
            }
            if (max_n <= 4 || s == max_n) {
                CC c = {(uint8_t)u, ns[i].vm, (uint16_t)(ns[i].om | (1<<(u-1))), i, -1};
                batch[bcnt++] = c; scands++;
                if (bcnt == bcap) { eval_batch(ns, batch, bcnt, s, max_n <= 4); bcnt = 0; }
            }
        }
        for (int l = 0; l < s; l++) {
            int r = s - 1 - l;
            for (int32_t i = ls[l]; i < le[l]; i++) for (int32_t j = ls[r]; j < le[r]; j++) for (int b = 5; b <= 9; b++) {
                if (b <= 7 && (l > r || (l == r && i > j))) continue;
                FP f; if (!eb(b, &ns[i].fp, &ns[j].fp, &f)) continue;
                uint64_t h1, h2; hash128(&f, &h1, &h2);
                if (!hset_insert(ht, h1, h2)) continue;
                if (store) {
                    if ((size_t)tot >= cap) { cap *= 2; ns = realloc(ns, cap * sizeof(Node)); }
                    Node nd = {(uint8_t)b, (uint8_t)s, (uint8_t)(ns[i].vm | ns[j].vm),
                               (uint16_t)(ns[i].om | ns[j].om | (1<<(b-1))), i, j, f};
                    ns[tot++] = nd;
                }
                if (max_n <= 4 || s == max_n) {
                    CC c = {(uint8_t)b, (uint8_t)(ns[i].vm | ns[j].vm),
                            (uint16_t)(ns[i].om | ns[j].om | (1<<(b-1))), i, j};
                    batch[bcnt++] = c; scands++;
                    if (bcnt == bcap) { eval_batch(ns, batch, bcnt, s, max_n <= 4); bcnt = 0; }
                }
            }
        }
        if (bcnt > 0) { eval_batch(ns, batch, bcnt, s, max_n <= 4); bcnt = 0; }
        le[s] = tot;
        clock_gettime(CLOCK_MONOTONIC, &s1);
        fprintf(stderr, "s=%d distinct=%lld cum_matches=%lld elapsed=%.2fs\n",
                s, (long long)scands, (long long)g_matches, (s1.tv_sec - s0.tv_sec) + 1e-9*(s1.tv_nsec - s0.tv_nsec));
    }
    fclose(fcsv);
    return 0;
}
