/*
 * Stage 5 — Parameterized Mechanical Enumeration of Recursive DTBR Routes.
 *
 * Uses exact double-61-bit-prime rational fingerprinting for canonical pool
 * construction (9 rational operators + constants {1, 2}, exhaustive generation of
 * candidates), and multi-point screening on the full
 * catalog matching grids.
 *
 * Step counter in Family C is renamed to 'k' (k = 1, 2, ...) so 'n' denotes
 * the expression size bound.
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
#define MAX_GPTS 9

static inline uint64_t addm(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return s >= p ? s - p : s;
}
static inline uint64_t subm(uint64_t a, uint64_t b, uint64_t p) {
    return a >= b ? a - b : a + p - b;
}
static inline uint64_t mulm(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((__uint128_t)a * b) % p);
}
static uint64_t powm(uint64_t a, uint64_t e, uint64_t p) {
    uint64_t r = 1;
    while (e) {
        if (e & 1) r = mulm(r, a, p);
        a = mulm(a, a, p);
        e >>= 1;
    }
    return r;
}
static inline uint64_t invm(uint64_t a, uint64_t p) { return powm(a, p - 2, p); }
static uint64_t frac_mod(int64_t num, int64_t den, uint64_t p) {
    uint64_t n = num >= 0 ? (uint64_t)num % p : p - ((uint64_t)(-num) % p);
    uint64_t d = (uint64_t)den % p;
    return mulm(n, invm(d, p), p);
}

// Op codes:
// 0 = leaf
// Unary: 1=inv, 2=half, 3=minus, 4=sqr
// Binary: 5=add(comm), 6=mul(comm), 7=avg(comm), 8=sub, 9=div
static const char *OP_NAMES[10] = {
    "leaf", "inv", "half", "minus", "sqr", "add", "mul", "avg", "sub", "div"
};

typedef struct {
    uint64_t v1[MAX_GPTS];
    uint64_t v2[MAX_GPTS];
} FP;

typedef struct {
    uint8_t op;
    uint8_t size;
    uint16_t ops_mask;
    uint8_t var_mask;
    int32_t left;
    int32_t right;
    FP fp;
} Node;

static inline uint64_t hash_fp(const FP *f, int gpts) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < gpts; i++) {
        h ^= f->v1[i]; h *= 1099511628211ULL;
        h ^= f->v2[i]; h *= 1099511628211ULL;
    }
    return h ? h : 1;
}

static int eval_unary_fp(int op, const FP *a, FP *out, int gpts) {
    int any_ok = 0;
    for (int i = 0; i < gpts; i++) {
        if (a->v1[i] == REFUSED) { out->v1[i] = out->v2[i] = REFUSED; continue; }
        if (op == 1) {
            if (a->v1[i] == 0 && a->v2[i] == 0) { out->v1[i] = out->v2[i] = REFUSED; continue; }
            out->v1[i] = a->v1[i] ? invm(a->v1[i], P1) : 0;
            out->v2[i] = a->v2[i] ? invm(a->v2[i], P2) : 0;
        } else if (op == 2) {
            out->v1[i] = mulm(a->v1[i], INV2_P1, P1);
            out->v2[i] = mulm(a->v2[i], INV2_P2, P2);
        } else if (op == 3) {
            out->v1[i] = a->v1[i] ? P1 - a->v1[i] : 0;
            out->v2[i] = a->v2[i] ? P2 - a->v2[i] : 0;
        } else {
            out->v1[i] = mulm(a->v1[i], a->v1[i], P1);
            out->v2[i] = mulm(a->v2[i], a->v2[i], P2);
        }
        any_ok = 1;
    }
    return any_ok;
}

static int eval_binary_fp(int op, const FP *a, const FP *b, FP *out, int gpts) {
    int any_ok = 0;
    for (int i = 0; i < gpts; i++) {
        if (a->v1[i] == REFUSED || b->v1[i] == REFUSED) { out->v1[i] = out->v2[i] = REFUSED; continue; }
        if (op == 5) {
            out->v1[i] = addm(a->v1[i], b->v1[i], P1);
            out->v2[i] = addm(a->v2[i], b->v2[i], P2);
        } else if (op == 6) {
            out->v1[i] = mulm(a->v1[i], b->v1[i], P1);
            out->v2[i] = mulm(a->v2[i], b->v2[i], P2);
        } else if (op == 7) {
            out->v1[i] = mulm(addm(a->v1[i], b->v1[i], P1), INV2_P1, P1);
            out->v2[i] = mulm(addm(a->v2[i], b->v2[i], P2), INV2_P2, P2);
        } else if (op == 8) {
            out->v1[i] = subm(a->v1[i], b->v1[i], P1);
            out->v2[i] = subm(a->v2[i], b->v2[i], P2);
        } else {
            if (b->v1[i] == 0 && b->v2[i] == 0) { out->v1[i] = out->v2[i] = REFUSED; continue; }
            out->v1[i] = b->v1[i] ? mulm(a->v1[i], invm(b->v1[i], P1), P1) : 0;
            out->v2[i] = b->v2[i] ? mulm(a->v2[i], invm(b->v2[i], P2), P2) : 0;
        }
        any_ok = 1;
    }
    return any_ok;
}

typedef struct {
    uint64_t *keys;
    int32_t *vals;
    size_t cap;
    size_t count;
} HashTable;

static void ht_init(HashTable *ht, size_t cap) {
    ht->cap = cap;
    ht->count = 0;
    ht->keys = (uint64_t *)calloc(cap, sizeof(uint64_t));
    ht->vals = (int32_t *)malloc(cap * sizeof(int32_t));
}
static void ht_free(HashTable *ht) { free(ht->keys); free(ht->vals); }

static int ht_insert(HashTable *ht, const FP *fp, int32_t idx, const Node *nodes, int gpts) {
    if (ht->count * 10 >= ht->cap * 7) {
        size_t ncap = ht->cap * 2;
        uint64_t *nkeys = (uint64_t *)calloc(ncap, sizeof(uint64_t));
        int32_t *nvals = (int32_t *)malloc(ncap * sizeof(int32_t));
        size_t mask = ncap - 1;
        for (size_t i = 0; i < ht->cap; i++) {
            if (ht->keys[i]) {
                size_t pos = ht->keys[i] & mask;
                while (nkeys[pos]) pos = (pos + 1) & mask;
                nkeys[pos] = ht->keys[i];
                nvals[pos] = ht->vals[i];
            }
        }
        free(ht->keys); free(ht->vals);
        ht->keys = nkeys; ht->vals = nvals; ht->cap = ncap;
    }
    uint64_t h = hash_fp(fp, gpts);
    size_t mask = ht->cap - 1;
    size_t pos = h & mask;
    while (ht->keys[pos]) {
        if (ht->keys[pos] == h) {
            const FP *ofp = &nodes[ht->vals[pos]].fp;
            int eq = 1;
            for (int i = 0; i < gpts; i++) {
                if (ofp->v1[i] != fp->v1[i] || ofp->v2[i] != fp->v2[i]) { eq = 0; break; }
            }
            if (eq) return 0;
        }
        pos = (pos + 1) & mask;
    }
    ht->keys[pos] = h;
    ht->vals[pos] = idx;
    ht->count++;
    return 1;
}

typedef struct {
    Node *nodes;
    size_t cap;
    int32_t total;
    int32_t lvl_start[12];
    int32_t lvl_end[12];
    uint64_t raw_counts[12];
    const char *leaf_names[8];
    int nleaves;
    int gpts;
} Pool;

static void build_pool(Pool *P, int nleaves, const char **leaf_names, const uint8_t *leaf_varmasks,
                       const FP *leaf_fps, int gpts, int max_size) {
    P->cap = 1 << 20;
    P->nodes = (Node *)malloc(P->cap * sizeof(Node));
    P->total = 0;
    P->nleaves = nleaves;
    P->gpts = gpts;
    for (int i = 0; i < nleaves; i++) P->leaf_names[i] = leaf_names[i];

    HashTable ht;
    ht_init(&ht, 1 << 21);

    P->lvl_start[0] = 0;
    P->raw_counts[0] = nleaves;
    for (int i = 0; i < nleaves; i++) {
        Node nd = {0, 0, 0, leaf_varmasks[i], i, -1, leaf_fps[i]};
        P->nodes[P->total] = nd;
        if (ht_insert(&ht, &nd.fp, P->total, P->nodes, gpts)) P->total++;
    }
    P->lvl_end[0] = P->total;

    for (int s = 1; s <= max_size; s++) {
        P->lvl_start[s] = P->total;
        uint64_t raw = 0;
        for (int32_t i = P->lvl_start[s - 1]; i < P->lvl_end[s - 1]; i++) {
            for (int u = 1; u <= 4; u++) {
                raw++;
                FP nfp;
                if (!eval_unary_fp(u, &P->nodes[i].fp, &nfp, gpts)) continue;
                if ((size_t)P->total >= P->cap) {
                    P->cap *= 2;
                    P->nodes = (Node *)realloc(P->nodes, P->cap * sizeof(Node));
                }
                Node nd = {(uint8_t)u, (uint8_t)s,
                           (uint16_t)(P->nodes[i].ops_mask | (1 << (u - 1))),
                           P->nodes[i].var_mask, i, -1, nfp};
                P->nodes[P->total] = nd;
                if (ht_insert(&ht, &nd.fp, P->total, P->nodes, gpts)) P->total++;
            }
        }
        for (int l = 0; l < s; l++) {
            int r = s - 1 - l;
            for (int32_t i = P->lvl_start[l]; i < P->lvl_end[l]; i++) {
                for (int32_t j = P->lvl_start[r]; j < P->lvl_end[r]; j++) {
                    for (int b = 5; b <= 9; b++) {
                        if (b <= 7 && (l > r || (l == r && i > j))) continue;
                        raw++;
                        FP nfp;
                        if (!eval_binary_fp(b, &P->nodes[i].fp, &P->nodes[j].fp, &nfp, gpts)) continue;
                        if ((size_t)P->total >= P->cap) {
                            P->cap *= 2;
                            P->nodes = (Node *)realloc(P->nodes, P->cap * sizeof(Node));
                        }
                        Node nd = {(uint8_t)b, (uint8_t)s,
                                   (uint16_t)(P->nodes[i].ops_mask | P->nodes[j].ops_mask | (1 << (b - 1))),
                                   (uint8_t)(P->nodes[i].var_mask | P->nodes[j].var_mask), i, j, nfp};
                        P->nodes[P->total] = nd;
                        if (ht_insert(&ht, &nd.fp, P->total, P->nodes, gpts)) P->total++;
                    }
                }
            }
        }
        P->lvl_end[s] = P->total;
        P->raw_counts[s] = raw;
    }
    ht_free(&ht);
}

static void format_node(const Pool *P, int32_t idx, char *buf, size_t *pos, size_t maxb) {
    const Node *nd = &P->nodes[idx];
    if (nd->op == 0) {
        *pos += snprintf(buf + *pos, maxb - *pos, "%s", P->leaf_names[nd->left]);
    } else if (nd->op <= 4) {
        *pos += snprintf(buf + *pos, maxb - *pos, "%s(", OP_NAMES[nd->op]);
        format_node(P, nd->left, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ")");
    } else {
        *pos += snprintf(buf + *pos, maxb - *pos, "%s(", OP_NAMES[nd->op]);
        format_node(P, nd->left, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ", ");
        format_node(P, nd->right, buf, pos, maxb);
        *pos += snprintf(buf + *pos, maxb - *pos, ")");
    }
}

static void format_ops_mask(uint16_t mask, char *buf, size_t maxb) {
    // Sorted alphabetically: add, avg, div, half, inv, minus, mul, sqr, sub
    static const int order[9] = {5, 7, 9, 2, 1, 3, 6, 4, 8};
    size_t pos = 0;
    buf[0] = '\0';
    for (int i = 0; i < 9; i++) {
        int op = order[i];
        if (mask & (1 << (op - 1))) {
            if (pos > 0) pos += snprintf(buf + pos, maxb - pos, ";");
            pos += snprintf(buf + pos, maxb - pos, "%s", OP_NAMES[op]);
        }
    }
}

// Fast float evaluator for an AST node
static inline int eval_flt(const Pool *P, int32_t idx, const double *env, double *out) {
    const Node *nd = &P->nodes[idx];
    if (nd->op == 0) { *out = env[nd->left]; return 1; }
    double a, b;
    if (!eval_flt(P, nd->left, env, &a)) return 0;
    if (nd->op <= 4) {
        if (nd->op == 1) { if (a == 0.0) return 0; *out = 1.0 / a; }
        else if (nd->op == 2) *out = 0.5 * a;
        else if (nd->op == 3) *out = -a;
        else *out = a * a;
        return isfinite(*out);
    }
    if (!eval_flt(P, nd->right, env, &b)) return 0;
    if (nd->op == 5) *out = a + b;
    else if (nd->op == 6) *out = a * b;
    else if (nd->op == 7) *out = 0.5 * (a + b);
    else if (nd->op == 8) *out = a - b;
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

// 20 unary catalog operators + 8 binary catalog operators
static const char *UNARY_CAT[20] = {
    "inv", "half", "minus", "sqr", "exp", "ln", "sqrt", "sigma",
    "sin", "cos", "tan", "arcsin", "arccos", "arctan",
    "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh"
};
static const char *BINARY_CAT[8] = {
    "add", "sub", "mul", "div", "avg", "logx", "pow", "hypot"
};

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

static int cat_binary(int id, double x, double y, double *out) {
    switch (id) {
        case 0: *out = x + y; return 1;
        case 1: *out = x - y; return 1;
        case 2: *out = x * y; return 1;
        case 3: if (y == 0.0) return 0; *out = x / y; return 1;
        case 4: *out = 0.5 * (x + y); return 1;
        case 5: if (x <= 0.0 || y <= 0.0 || x == 1.0) return 0; *out = log(y) / log(x); return 1;
        case 6: if (x <= 0.0) return 0; *out = pow(x, y); return 1;
        case 7: *out = hypot(x, y); return 1;
    }
    return 0;
}

static inline int approx_eq(double a, double b, double tol) {
    if (!isfinite(a) || !isfinite(b)) return 0;
    double scale = fabs(b) > 1.0 ? fabs(b) : 1.0;
    return fabs(a - b) <= tol * scale;
}

// ---------- Family A runner ----------
static int run_1var_flt(const Pool *P, int32_t idx, double x, double a0, int steps, double *lim) {
    double env[4] = {a0, x, 1.0, 2.0};
    double seq[135];
    seq[0] = a0;
    int len = 1;
    for (int s = 1; s <= steps; s++) {
        double nf;
        if (!eval_flt(P, idx, env, &nf)) return 0; // refused
        if (fabs(nf) > 1e100) return 0; // divergent
        seq[len++] = nf;
        env[0] = nf;
        if (s >= 15 && fabs(seq[len-1] - seq[len-2]) < 1e-13 && fabs(seq[len-2] - seq[len-3]) < 1e-13)
            break;
    }
    double last = seq[len - 1];
    if (fabs(last) > 1e10) return 0;
    // Period check
    for (int per = 2; per <= 6; per++) {
        if (len >= 24 && fabs(seq[len-1] - seq[len-2]) > 1e-7) {
            int ok = 1;
            for (int k = 0; k < per * 2; k++) {
                if (fabs(seq[len-1-k] - seq[len-1-k-per]) >= 1e-10) { ok = 0; break; }
            }
            if (ok) return 0;
        }
    }
    double tail_max = 0.0, t0 = fabs(seq[len-5] - seq[len-6]), t4 = fabs(seq[len-1] - seq[len-2]);
    for (int k = len - 5; k < len; k++) {
        double d = fabs(seq[k] - seq[k-1]);
        if (d > tail_max) tail_max = d;
    }
    if (tail_max < 1e-8 || (t4 < 0.98 * t0 && tail_max < 1e-2)) {
        *lim = last;
        return 1;
    }
    return 0;
}

static void run_family_a(int max_n, FILE *out_csv, FILE *stats_json) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    // Same 9-point grid as Stage 4
    int64_t an[9]={2,3,1,-1,5,-3,7,3,2}, ad[9]={1,1,2,2,3,2,2,5,1};
    int64_t xn[9]={3,2,3,2,7,-1,-5,2,0}, xd[9]={1,1,2,1,5,3,4,7,1};
    FP leaves[4];
    for (int i = 0; i < 9; i++) {
        leaves[0].v1[i] = frac_mod(an[i], ad[i], P1); leaves[0].v2[i] = frac_mod(an[i], ad[i], P2);
        leaves[1].v1[i] = frac_mod(xn[i], xd[i], P1); leaves[1].v2[i] = frac_mod(xn[i], xd[i], P2);
        leaves[2].v1[i] = 1; leaves[2].v2[i] = 1;
        leaves[3].v1[i] = 2; leaves[3].v2[i] = 2;
    }
    const char *names[4] = {"a", "x", "1", "2"};
    const uint8_t vmasks[4] = {1, 2, 0, 0};
    Pool P;
    build_pool(&P, 4, names, vmasks, leaves, 9, max_n);

    static const double X_GRID[12] = {-2.0, -1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 0.75, 1.0, 2.0, 3.0, 5.0};
    static const double A0_GRID[4] = {0.25, 0.5, 1.0, 2.0};
    // Precompute catalog values
    double cat_u[20][12];
    int cat_u_ok[20][12];
    int cat_u_dom[20];
    for (int u = 0; u < 20; u++) {
        cat_u_dom[u] = 0;
        for (int xi = 0; xi < 12; xi++) {
            cat_u_ok[u][xi] = cat_unary(u, X_GRID[xi], &cat_u[u][xi]);
            if (cat_u_ok[u][xi]) cat_u_dom[u]++;
        }
    }

    fprintf(stats_json, "  \"A_1var\": [\n");
    for (int n = 1; n <= max_n; n++) {
        struct timespec s0, s1;
        clock_gettime(CLOCK_MONOTONIC, &s0);
        int32_t start = P.lvl_start[n], end = P.lvl_end[n];
        int64_t cands_with_a = 0, matches_n = 0;

        #pragma omp parallel for schedule(dynamic, 256) reduction(+:cands_with_a,matches_n)
        for (int32_t idx = start; idx < end; idx++) {
            if (!(P.nodes[idx].var_mask & 1)) continue; // must contain 'a'
            cands_with_a++;
            int has_x = (P.nodes[idx].var_mask & 2) != 0;
            double x_lim[12];
            int x_ok[12];
            int x_a0_cnt[12];
            int ok_total = 0;
            int fail_total = 0;

            if (!has_x) {
                // Constant candidate: test a0 grid at x=1
                double lv = 0.0;
                int got = 0;
                for (int ai = 0; ai < 4; ai++) {
                    double l;
                    if (run_1var_flt(&P, idx, 1.0, A0_GRID[ai], 100, &l)) {
                        if (!got) { lv = l; got = 1; }
                    }
                }
                if (got) {
                    const char *cnames[2] = {"e", "pi"};
                    const double cvals[2] = {M_E, M_PI};
                    for (int ci = 0; ci < 2; ci++) {
                        if (approx_eq(lv, cvals[ci], 1e-6)) {
                            char expr[512], ops[128];
                            size_t pos = 0;
                            format_node(&P, idx, expr, &pos, sizeof(expr));
                            format_ops_mask(P.nodes[idx].ops_mask, ops, sizeof(ops));
                            #pragma omp critical
                            {
                                fprintf(out_csv, "A_1var,%d,\"%s\",%s,%s,constant,constant,1,1\n",
                                        n, expr, ops, cnames[ci]);
                            }
                            matches_n++;
                        }
                    }
                }
                continue;
            }

            // Evaluate on X_GRID with multi-point early abort (> 9 failures -> < 3 possible)
            for (int xi = 0; xi < 12; xi++) {
                x_ok[xi] = 0;
                x_a0_cnt[xi] = 0;
                double lv = 0.0;
                for (int ai = 0; ai < 4; ai++) {
                    double l;
                    if (run_1var_flt(&P, idx, X_GRID[xi], A0_GRID[ai], 100, &l)) {
                        if (!x_ok[xi]) { lv = l; x_ok[xi] = 1; x_a0_cnt[xi] = 1; }
                        else if (approx_eq(l, lv, 1e-6)) x_a0_cnt[xi]++;
                    }
                }
                if (x_ok[xi]) { x_lim[xi] = lv; ok_total++; }
                else {
                    fail_total++;
                    if (fail_total > 9) break;
                }
            }
            if (ok_total < 3) continue;

            for (int u = 0; u < 20; u++) {
                int ok_xs = 0, bad = 0, all_a0 = 1;
                for (int xi = 0; xi < 12; xi++) {
                    if (!x_ok[xi] || !cat_u_ok[u][xi]) continue;
                    if (approx_eq(x_lim[xi], cat_u[u][xi], 1e-6)) {
                        ok_xs++;
                        if (x_a0_cnt[xi] < 4) all_a0 = 0;
                    } else { bad = 1; break; }
                }
                if (!bad && ok_xs >= 3) {
                    const char *cov = (ok_xs == cat_u_dom[u] && all_a0) ? "strict_on_grid" : "domain_restricted";
                    char expr[512], ops[128];
                    size_t pos = 0;
                    format_node(&P, idx, expr, &pos, sizeof(expr));
                    format_ops_mask(P.nodes[idx].ops_mask, ops, sizeof(ops));
                    #pragma omp critical
                    {
                        fprintf(out_csv, "A_1var,%d,\"%s\",%s,%s,unary_op,%s,%d,%d\n",
                                n, expr, ops, UNARY_CAT[u], cov, ok_xs, cat_u_dom[u]);
                    }
                    matches_n++;
                }
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &s1);
        double dt = (s1.tv_sec - s0.tv_sec) + 1e-9 * (s1.tv_nsec - s0.tv_nsec);
        fprintf(stderr, "[A_1var] n=%d | raw=%llu | distinct=%d | cands_a=%lld | matches=%lld | %.2fs\n",
                n, (unsigned long long)P.raw_counts[n], end - start, (long long)cands_with_a, (long long)matches_n, dt);
        fprintf(stats_json, "    {\"n\": %d, \"raw\": %llu, \"distinct\": %d, \"candidates\": %lld, \"matches\": %lld, \"elapsed_s\": %.2f}%s\n",
                n, (unsigned long long)P.raw_counts[n], end - start, (long long)cands_with_a, (long long)matches_n, dt,
                n < max_n ? "," : "");
    }
    fprintf(stats_json, "  ],\n");
    free(P.nodes);
}

// ---------- Family B runner ----------
static int run_2var_flt(const Pool *P, int32_t i1, int32_t i2, double a0, double b0, int steps, double *la, double *lb) {
    double env[2] = {a0, b0};
    double sa[85], sb[85];
    sa[0] = a0; sb[0] = b0;
    int len = 1;
    for (int s = 1; s <= steps; s++) {
        double na, nb;
        if (!eval_flt(P, i1, env, &na) || !eval_flt(P, i2, env, &nb)) return 0;
        if (fabs(na) > 1e100 || fabs(nb) > 1e100) return 0;
        sa[len] = na; sb[len] = nb; len++;
        env[0] = na; env[1] = nb;
        if (s >= 12 && fabs(sa[len-1]-sa[len-2]) < 1e-13 && fabs(sb[len-1]-sb[len-2]) < 1e-13) break;
    }
    double ea = sa[len-1], eb = sb[len-1];
    if (fabs(ea) > 1e10 || fabs(eb) > 1e10) return 0;
    for (int per = 2; per <= 5; per++) {
        if (len >= 20 && (fabs(sa[len-1]-sa[len-2]) > 1e-7 || fabs(sb[len-1]-sb[len-2]) > 1e-7)) {
            int ok = 1;
            for (int k = 0; k < per * 2; k++) {
                if (fabs(sa[len-1-k]-sa[len-1-k-per]) >= 1e-10 || fabs(sb[len-1-k]-sb[len-1-k-per]) >= 1e-10) {
                    ok = 0; break;
                }
            }
            if (ok) return 0;
        }
    }
    double tma = 0.0, tmb = 0.0;
    for (int k = len - 5; k < len; k++) {
        double da = fabs(sa[k]-sa[k-1]), db = fabs(sb[k]-sb[k-1]);
        if (da > tma) tma = da;
        if (db > tmb) tmb = db;
    }
    double da0 = fabs(sa[len-5]-sa[len-6]), da4 = fabs(sa[len-1]-sa[len-2]);
    double db0 = fabs(sb[len-5]-sb[len-6]), db4 = fabs(sb[len-1]-sb[len-2]);
    if ((tma < 1e-8 && tmb < 1e-8) || (da4 < 0.98*da0 && db4 < 0.98*db0 && tma < 1e-2 && tmb < 1e-2)) {
        *la = ea; *lb = eb;
        return 1;
    }
    return 0;
}

static void run_family_b(int max_n, FILE *out_csv, FILE *stats_json) {
    // Leaves {a, b}; n = size(f1) + size(f2), so component max size = max_n - 1
    int64_t an[6]={2,3,1,-1,7,5}, ad[6]={1,1,2,2,2,7};
    int64_t bn[6]={3,2,5,7,-3,11}, bd[6]={1,1,3,5,4,3};
    FP leaves[2];
    for (int i = 0; i < 6; i++) {
        leaves[0].v1[i] = frac_mod(an[i], ad[i], P1); leaves[0].v2[i] = frac_mod(an[i], ad[i], P2);
        leaves[1].v1[i] = frac_mod(bn[i], bd[i], P1); leaves[1].v2[i] = frac_mod(bn[i], bd[i], P2);
    }
    const char *names[2] = {"a", "b"};
    const uint8_t vmasks[2] = {1, 2};
    Pool P;
    build_pool(&P, 2, names, vmasks, leaves, 6, max_n - 1);

    // Collect components containing both a and b per size
    int32_t *comp[10];
    int32_t comp_n[10];
    for (int s = 1; s <= max_n - 1; s++) {
        int32_t cnt = 0;
        for (int32_t i = P.lvl_start[s]; i < P.lvl_end[s]; i++)
            if (P.nodes[i].var_mask == 3) cnt++;
        comp[s] = (int32_t *)malloc(cnt * sizeof(int32_t));
        comp_n[s] = 0;
        for (int32_t i = P.lvl_start[s]; i < P.lvl_end[s]; i++)
            if (P.nodes[i].var_mask == 3) comp[s][comp_n[s]++] = i;
    }

    static const double XY_X[6] = {2.0, 3.0, 5.0, 0.5, 3.0, 5.0};
    static const double XY_Y[6] = {1.0, 1.0, 1.0, 1.0, 2.0, 3.0};
    double cat_u[20][4]; int cat_u_ok[20][4];
    for (int u = 0; u < 20; u++)
        for (int i = 0; i < 4; i++) cat_u_ok[u][i] = cat_unary(u, XY_X[i], &cat_u[u][i]);
    double cat_b[8][6]; int cat_b_ok[8][6];
    for (int b = 0; b < 8; b++)
        for (int i = 0; i < 6; i++) cat_b_ok[b][i] = cat_binary(b, XY_X[i], XY_Y[i], &cat_b[b][i]);

    fprintf(stats_json, "  \"B_coupled_2var\": [\n");
    for (int n = 2; n <= max_n; n++) {
        struct timespec s0, s1;
        clock_gettime(CLOCK_MONOTONIC, &s0);
        int64_t pairs_n = 0, matches_n = 0;

        for (int s1 = 1; s1 < n; s1++) {
            int s2 = n - s1;
            int32_t n1 = comp_n[s1], n2 = comp_n[s2];
            #pragma omp parallel for schedule(dynamic, 4) reduction(+:pairs_n,matches_n)
            for (int32_t a = 0; a < n1; a++) {
                int32_t i1 = comp[s1][a];
                for (int32_t b = 0; b < n2; b++) {
                    int32_t i2 = comp[s2][b];
                    if (i1 == i2) continue;
                    pairs_n++;
                    // Test the 4 y=1 points first; if any fails, neither unary nor binary can match!
                    double la[6], lb[6];
                    int ok4 = 1;
                    for (int k = 0; k < 4; k++) {
                        if (!run_2var_flt(&P, i1, i2, XY_X[k], XY_Y[k], 80, &la[k], &lb[k])) {
                            ok4 = 0; break;
                        }
                    }
                    if (!ok4) continue;
                    uint16_t ops_mask = P.nodes[i1].ops_mask | P.nodes[i2].ops_mask;
                    // Check unary at y=1
                    for (int u = 0; u < 20; u++) {
                        int ok = 1;
                        for (int k = 0; k < 4; k++) {
                            if (!cat_u_ok[u][k] || !approx_eq(la[k], cat_u[u][k], 1e-6)) { ok = 0; break; }
                        }
                        if (ok) {
                            char e1[256], e2[256], ops[128];
                            size_t p1 = 0, p2 = 0;
                            format_node(&P, i1, e1, &p1, sizeof(e1));
                            format_node(&P, i2, e2, &p2, sizeof(e2));
                            format_ops_mask(ops_mask, ops, sizeof(ops));
                            #pragma omp critical
                            {
                                fprintf(out_csv, "B_coupled_2var,%d,\"(%s, %s)\",%s,%s,unary_op_at_y1,domain_restricted,4,4\n",
                                        n, e1, e2, ops, UNARY_CAT[u]);
                            }
                            matches_n++;
                        }
                    }
                    // Check remaining 2 points for binary
                    if (run_2var_flt(&P, i1, i2, XY_X[4], XY_Y[4], 80, &la[4], &lb[4]) &&
                        run_2var_flt(&P, i1, i2, XY_X[5], XY_Y[5], 80, &la[5], &lb[5])) {
                        for (int bi = 0; bi < 8; bi++) {
                            int ok = 1;
                            for (int k = 0; k < 6; k++) {
                                if (!cat_b_ok[bi][k] || !approx_eq(la[k], cat_b[bi][k], 1e-6)) { ok = 0; break; }
                            }
                            if (ok) {
                                char e1[256], e2[256], ops[128];
                                size_t p1 = 0, p2 = 0;
                                format_node(&P, i1, e1, &p1, sizeof(e1));
                                format_node(&P, i2, e2, &p2, sizeof(e2));
                                format_ops_mask(ops_mask, ops, sizeof(ops));
                                #pragma omp critical
                                {
                                    fprintf(out_csv, "B_coupled_2var,%d,\"(%s, %s)\",%s,%s,binary_op,domain_restricted,6,6\n",
                                            n, e1, e2, ops, BINARY_CAT[bi]);
                                }
                                matches_n++;
                            }
                        }
                    }
                }
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &s1);
        double dt = (s1.tv_sec - s0.tv_sec) + 1e-9 * (s1.tv_nsec - s0.tv_nsec);
        fprintf(stderr, "[B_coupled_2var] n=%d | pairs=%lld | matches=%lld | %.2fs\n",
                n, (long long)pairs_n, (long long)matches_n, dt);
        fprintf(stats_json, "    {\"n\": %d, \"pairs\": %lld, \"matches\": %lld, \"elapsed_s\": %.2f}%s\n",
                n, (long long)pairs_n, (long long)matches_n, dt, n < max_n ? "," : "");
    }
    fprintf(stats_json, "  ],\n");
    for (int s = 1; s <= max_n - 1; s++) free(comp[s]);
    free(P.nodes);
}

// ---------- Family C runner ----------
static int gen_terms_flt(const Pool *P, int32_t idx, double t0, double x, int N, double *terms) {
    terms[0] = t0;
    double tf = t0;
    for (int k = 1; k < N; k++) {
        double env[5] = {tf, (double)k, x, 1.0, 2.0};
        double nf;
        if (!eval_flt(P, idx, env, &nf)) return 0;
        if (fabs(nf) > 1e100) return 0;
        terms[k] = nf;
        tf = nf;
    }
    return 1;
}

static int fold_classify_flt(int B, double A0, const double *terms, int N, double *lim) {
    double A = A0;
    double seq[135];
    seq[0] = A;
    for (int k = 0; k < N; k++) {
        double nxt;
        if (!eval_bin_flt(B, A, terms[k], &nxt)) return 0;
        if (fabs(nxt) > 1e100) return 0;
        A = nxt;
        seq[k + 1] = A;
    }
    int len = N + 1;
    if (fabs(A) > 1e10) return 0;
    // Constant check
    int is_const = (len >= 10 && fabs(seq[3] - seq[2]) < 1e-14);
    if (is_const) {
        for (int k = 1; k <= 5; k++) if (fabs(seq[len-1] - seq[len-1-k]) >= 1e-14) { is_const = 0; break; }
    }
    if (is_const) { *lim = A; return 1; }
    // Period check
    for (int per = 2; per <= 4; per++) {
        if (len >= 20 && fabs(seq[len-1] - seq[len-2]) > 1e-7) {
            int ok = 1;
            for (int k = 0; k < per * 2; k++) {
                if (fabs(seq[len-1-k] - seq[len-1-k-per]) >= 1e-10) { ok = 0; break; }
            }
            if (ok) return 0;
        }
    }
    double tail_max = 0.0, t0 = fabs(seq[len-5] - seq[len-6]), t4 = fabs(seq[len-1] - seq[len-2]);
    for (int k = len - 5; k < len; k++) {
        double d = fabs(seq[k] - seq[k-1]);
        if (d > tail_max) tail_max = d;
    }
    if (tail_max < 1e-8) { *lim = A; return 1; }
    if (t4 < 0.99 * t0 && tail_max < 1e-2) { *lim = A; return 2; }
    return 0;
}

static void run_family_c(int max_n, FILE *out_csv, FILE *stats_json) {
    // Leaves {t, k, x, 1, 2} — counter renamed from n to k!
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
    const char *names[5] = {"t", "k", "x", "1", "2"};
    const uint8_t vmasks[5] = {1, 2, 4, 0, 0};
    Pool P;
    build_pool(&P, 5, names, vmasks, leaves, 7, max_n);

    // 10 test points for x (includes -1/4 and 3/2 in addition to Stage 4's 8 points)
    static const double X_TEST[10] = {-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0};
    double cat_u[20][10];
    int cat_u_ok[20][10];
    int cat_u_dom[20];
    for (int u = 0; u < 20; u++) {
        cat_u_dom[u] = 0;
        for (int xi = 0; xi < 10; xi++) {
            cat_u_ok[u][xi] = cat_unary(u, X_TEST[xi], &cat_u[u][xi]);
            if (cat_u_ok[u][xi]) cat_u_dom[u]++;
        }
    }

    fprintf(stats_json, "  \"C_accum_rec\": [\n");
    for (int n = 1; n <= max_n; n++) {
        struct timespec s0, s1;
        clock_gettime(CLOCK_MONOTONIC, &s0);
        int32_t start = P.lvl_start[n], end = P.lvl_end[n];
        int64_t term_recs = 0, instances = 0, matches_n = 0;

        #pragma omp parallel for schedule(dynamic, 128) reduction(+:term_recs,instances,matches_n)
        for (int32_t idx = start; idx < end; idx++) {
            uint8_t vm = P.nodes[idx].var_mask;
            if (!(vm & 3)) continue; // must contain t or k
            term_recs++;
            int has_x = (vm & 4) != 0;

            if (!has_x) {
                instances += 10; // 1 t0 x 5 B x 2 A0
                double terms[85];
                if (!gen_terms_flt(&P, idx, 1.0, 0.5, 80, terms)) continue;
                for (int B = 5; B <= 9; B++) {
                    for (int a0i = 0; a0i < 2; a0i++) {
                        double lv;
                        if (!fold_classify_flt(B, (double)a0i, terms, 80, &lv)) continue;
                        const char *cnames[2] = {"e", "pi"};
                        const double cvals[2] = {M_E, M_PI};
                        for (int ci = 0; ci < 2; ci++) {
                            if (approx_eq(lv, cvals[ci], 1e-6)) {
                                char gstr[512], ops[128];
                                size_t pos = 0;
                                format_node(&P, idx, gstr, &pos, sizeof(gstr));
                                uint16_t umask = P.nodes[idx].ops_mask | (1 << (B - 1));
                                format_ops_mask(umask, ops, sizeof(ops));
                                #pragma omp critical
                                {
                                    fprintf(out_csv, "C_accum_rec,%d,\"fold(%s, A0=%d, t0=1, t'=%s)\",%s,%s,constant,constant,1,1\n",
                                            n, OP_NAMES[B], a0i, gstr, ops, cnames[ci]);
                                }
                                matches_n++;
                            }
                        }
                    }
                }
                continue;
            }

            // Parametric in x: t0 in {1, x}
            instances += 20;
            for (int t0_kind = 0; t0_kind < 2; t0_kind++) {
                double terms[10][50];
                int t_ok[10];
                int ok_t = 0, fail_t = 0;
                for (int xi = 0; xi < 10; xi++) {
                    double t0v = (t0_kind == 0) ? 1.0 : X_TEST[xi];
                    t_ok[xi] = gen_terms_flt(&P, idx, t0v, X_TEST[xi], 48, terms[xi]);
                    if (t_ok[xi]) ok_t++;
                    else { fail_t++; if (fail_t > 7) break; } // < 3 points left -> impossible
                }
                if (ok_t < 3) continue;

                for (int B = 5; B <= 9; B++) {
                    for (int a0i = 0; a0i < 2; a0i++) {
                        double x_lim[10];
                        int x_ok[10];
                        int ok_x = 0, fail_x = 0;
                        for (int xi = 0; xi < 10; xi++) {
                            if (!t_ok[xi]) { x_ok[xi] = 0; fail_x++; if (fail_x > 7) break; continue; }
                            int fc = fold_classify_flt(B, (double)a0i, terms[xi], 48, &x_lim[xi]);
                            if (fc == 2) {
                                double tlong[125];
                                double t0v = (t0_kind == 0) ? 1.0 : X_TEST[xi];
                                if (gen_terms_flt(&P, idx, t0v, X_TEST[xi], 120, tlong)) {
                                    fc = fold_classify_flt(B, (double)a0i, tlong, 120, &x_lim[xi]);
                                }
                            }
                            x_ok[xi] = (fc > 0);
                            if (x_ok[xi]) ok_x++;
                            else { fail_x++; if (fail_x > 7) break; }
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
                                const char *cov = (ok_xs == cat_u_dom[u]) ? "strict_on_grid" : "domain_restricted";
                                char gstr[512], ops[128];
                                size_t pos = 0;
                                format_node(&P, idx, gstr, &pos, sizeof(gstr));
                                uint16_t umask = P.nodes[idx].ops_mask | (1 << (B - 1));
                                format_ops_mask(umask, ops, sizeof(ops));
                                #pragma omp critical
                                {
                                    fprintf(out_csv, "C_accum_rec,%d,\"fold(%s, A0=%d, t0=%s, t'=%s)\",%s,%s,unary_op,%s,%d,%d\n",
                                            n, OP_NAMES[B], a0i, t0_kind == 0 ? "1" : "x", gstr, ops, UNARY_CAT[u], cov, ok_xs, cat_u_dom[u]);
                                }
                                matches_n++;
                            }
                        }
                    }
                }
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &s1);
        double dt = (s1.tv_sec - s0.tv_sec) + 1e-9 * (s1.tv_nsec - s0.tv_nsec);
        fprintf(stderr, "[C_accum_rec] n=%d | raw=%llu | distinct=%d | term_recs=%lld | inst=%lld | matches=%lld | %.2fs\n",
                n, (unsigned long long)P.raw_counts[n], end - start, (long long)term_recs, (long long)instances, (long long)matches_n, dt);
        fprintf(stats_json, "    {\"n\": %d, \"raw\": %llu, \"distinct\": %d, \"term_recurrences\": %lld, \"instances\": %lld, \"matches\": %lld, \"elapsed_s\": %.2f}%s\n",
                n, (unsigned long long)P.raw_counts[n], end - start, (long long)term_recs, (long long)instances, (long long)matches_n, dt,
                n < max_n ? "," : "");
    }
    fprintf(stats_json, "  ]\n");
    free(P.nodes);
}

int main(int argc, char **argv) {
    int maxA = argc > 1 ? atoi(argv[1]) : 4;
    int maxB = argc > 2 ? atoi(argv[2]) : 5;
    int maxC = argc > 3 ? atoi(argv[3]) : 4;
    const char *csv_path = argc > 4 ? argv[4] : "stage5_complete_matches_raw.csv";
    const char *json_path = argc > 5 ? argv[5] : "stage5_complete_stats.json";

    FILE *fcsv = fopen(csv_path, "w");
    FILE *fjs = fopen(json_path, "w");
    fprintf(fcsv, "family,n,expr,used_ops,target,target_kind,domain_status,matched_x_count,domain_x_count\n");
    fprintf(fjs, "{\n");
    run_family_a(maxA, fcsv, fjs);
    run_family_b(maxB, fcsv, fjs);
    run_family_c(maxC, fcsv, fjs);
    fprintf(fjs, "}\n");
    fclose(fcsv);
    fclose(fjs);
    return 0;
}
