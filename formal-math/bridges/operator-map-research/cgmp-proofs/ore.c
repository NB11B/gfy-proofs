#include "ore.h"
#include <stdlib.h>
#include <string.h>

static void *xrealloc_ore(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1);
    if (!p) {
        fprintf(stderr, "FATAL: out of memory in ore\n");
        exit(2);
    }
    return p;
}

static unsigned long ipow_ul(unsigned long base, unsigned int exp) {
    unsigned long res = 1;
    for (unsigned int i = 0; i < exp; i++) res *= base;
    return res;
}

static void mpq_pow_ui(mpq_t out, const mpq_t base, unsigned int exp) {
    mpq_set_ui(out, 1, 1);
    if (exp == 0) return;
    mpq_t b;
    mpq_init(b);
    mpq_set(b, base);
    unsigned int e = exp;
    while (e > 0) {
        if (e & 1U) mpq_mul(out, out, b);
        e >>= 1U;
        if (e > 0) mpq_mul(b, b, b);
    }
    mpq_clear(b);
}

static void mpq_binom(mpq_t out, unsigned int n, unsigned int k) {
    mpz_t b;
    mpz_init(b);
    mpz_bin_uiui(b, n, k);
    mpq_set_z(out, b);
    mpz_clear(b);
}

/* ==================== ExpRat ==================== */

void er_init(ExpRat *e) {
    e->t = NULL;
    e->len = 0;
    e->cap = 0;
}

void er_clear(ExpRat *e) {
    for (size_t i = 0; i < e->len; i++) {
        mpq_clear(e->t[i].rate);
        rat_clear(&e->t[i].coeff);
    }
    free(e->t);
    e->t = NULL;
    e->len = 0;
    e->cap = 0;
}

void er_zero(ExpRat *e) {
    for (size_t i = 0; i < e->len; i++) {
        mpq_clear(e->t[i].rate);
        rat_clear(&e->t[i].coeff);
    }
    e->len = 0;
}

static void er_reserve(ExpRat *e, size_t n) {
    if (n <= e->cap) return;
    size_t nc = e->cap ? e->cap * 2 : 4;
    while (nc < n) nc *= 2;
    e->t = xrealloc_ore(e->t, nc * sizeof(ExpTerm));
    e->cap = nc;
}

void er_set(ExpRat *dst, const ExpRat *src) {
    if (dst == src) return;
    er_zero(dst);
    er_reserve(dst, src->len);
    for (size_t i = 0; i < src->len; i++) {
        mpq_init(dst->t[i].rate);
        mpq_set(dst->t[i].rate, src->t[i].rate);
        rat_init(&dst->t[i].coeff);
        rat_set(&dst->t[i].coeff, &src->t[i].coeff);
    }
    dst->len = src->len;
}

void er_set_rat(ExpRat *dst, const Rat *r) {
    er_zero(dst);
    if (rat_is_zero(r)) return;
    mpq_t z;
    mpq_init(z);
    mpq_set_ui(z, 0, 1);
    er_add_term(dst, z, r);
    mpq_clear(z);
}

void er_add_term(ExpRat *e, const mpq_t rate, const Rat *coeff) {
    if (rat_is_zero(coeff)) return;
    /* Binary search for rate */
    size_t lo = 0, hi = e->len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int cmp = mpq_cmp(e->t[mid].rate, rate);
        if (cmp < 0) lo = mid + 1;
        else hi = mid;
    }
    if (lo < e->len && mpq_cmp(e->t[lo].rate, rate) == 0) {
        rat_add(&e->t[lo].coeff, &e->t[lo].coeff, coeff);
        if (rat_is_zero(&e->t[lo].coeff)) {
            mpq_clear(e->t[lo].rate);
            rat_clear(&e->t[lo].coeff);
            if (lo + 1 < e->len) {
                memmove(&e->t[lo], &e->t[lo + 1], (e->len - lo - 1) * sizeof(ExpTerm));
            }
            e->len--;
        }
        return;
    }
    er_reserve(e, e->len + 1);
    if (lo < e->len) {
        memmove(&e->t[lo + 1], &e->t[lo], (e->len - lo) * sizeof(ExpTerm));
    }
    mpq_init(e->t[lo].rate);
    mpq_set(e->t[lo].rate, rate);
    rat_init(&e->t[lo].coeff);
    rat_set(&e->t[lo].coeff, coeff);
    e->len++;
}

int er_is_zero(const ExpRat *e) {
    return e->len == 0;
}

int er_equal(const ExpRat *a, const ExpRat *b) {
    if (a->len != b->len) return 0;
    for (size_t i = 0; i < a->len; i++) {
        if (mpq_cmp(a->t[i].rate, b->t[i].rate) != 0) return 0;
        if (!rat_equal(&a->t[i].coeff, &b->t[i].coeff)) return 0;
    }
    return 1;
}

void er_add(ExpRat *out, const ExpRat *a, const ExpRat *b) {
    ExpRat res;
    er_init(&res);
    er_set(&res, a);
    for (size_t i = 0; i < b->len; i++) {
        er_add_term(&res, b->t[i].rate, &b->t[i].coeff);
    }
    er_set(out, &res);
    er_clear(&res);
}

void er_sub(ExpRat *out, const ExpRat *a, const ExpRat *b) {
    ExpRat res;
    er_init(&res);
    er_set(&res, a);
    Rat neg;
    rat_init(&neg);
    for (size_t i = 0; i < b->len; i++) {
        rat_neg(&neg, &b->t[i].coeff);
        er_add_term(&res, b->t[i].rate, &neg);
    }
    rat_clear(&neg);
    er_set(out, &res);
    er_clear(&res);
}

void er_scale_q(ExpRat *out, const ExpRat *a, const mpq_t s) {
    if (mpq_sgn(s) == 0 || er_is_zero(a)) {
        er_zero(out);
        return;
    }
    ExpRat res;
    er_init(&res);
    Rat tmp;
    rat_init(&tmp);
    for (size_t i = 0; i < a->len; i++) {
        rat_scale_q(&tmp, &a->t[i].coeff, s);
        er_add_term(&res, a->t[i].rate, &tmp);
    }
    rat_clear(&tmp);
    er_set(out, &res);
    er_clear(&res);
}

void er_mul(ExpRat *out, const ExpRat *a, const ExpRat *b) {
    if (er_is_zero(a) || er_is_zero(b)) {
        er_zero(out);
        return;
    }
    ExpRat res;
    er_init(&res);
    mpq_t rsum;
    mpq_init(rsum);
    Rat cprod;
    rat_init(&cprod);
    for (size_t i = 0; i < a->len; i++) {
        for (size_t j = 0; j < b->len; j++) {
            mpq_add(rsum, a->t[i].rate, b->t[j].rate);
            rat_mul(&cprod, &a->t[i].coeff, &b->t[j].coeff);
            er_add_term(&res, rsum, &cprod);
        }
    }
    mpq_clear(rsum);
    rat_clear(&cprod);
    er_set(out, &res);
    er_clear(&res);
}

void er_deriv(ExpRat *out, const ExpRat *a) {
    ExpRat res;
    er_init(&res);
    Rat d, rc, sum;
    rat_init(&d); rat_init(&rc); rat_init(&sum);
    for (size_t i = 0; i < a->len; i++) {
        rat_deriv(&d, &a->t[i].coeff);
        rat_scale_q(&rc, &a->t[i].coeff, a->t[i].rate);
        rat_add(&sum, &d, &rc);
        er_add_term(&res, a->t[i].rate, &sum);
    }
    rat_clear(&d); rat_clear(&rc); rat_clear(&sum);
    er_set(out, &res);
    er_clear(&res);
}

void er_dilate(ExpRat *out, const ExpRat *a, const mpq_t s) {
    ExpRat res;
    er_init(&res);
    mpq_t nr;
    mpq_init(nr);
    Rat nc;
    rat_init(&nc);
    for (size_t i = 0; i < a->len; i++) {
        mpq_mul(nr, a->t[i].rate, s);
        rat_subst_ax(&nc, &a->t[i].coeff, s);
        er_add_term(&res, nr, &nc);
    }
    mpq_clear(nr);
    rat_clear(&nc);
    er_set(out, &res);
    er_clear(&res);
}

/* ==================== DilOp ==================== */

void dil_init(DilOp *op) {
    op->t = NULL;
    op->len = 0;
    op->cap = 0;
}

void dil_clear(DilOp *op) {
    for (size_t i = 0; i < op->len; i++) {
        mpq_clear(op->t[i].scale);
        er_clear(&op->t[i].coeff);
    }
    free(op->t);
    op->t = NULL;
    op->len = 0;
    op->cap = 0;
}

void dil_zero(DilOp *op) {
    for (size_t i = 0; i < op->len; i++) {
        mpq_clear(op->t[i].scale);
        er_clear(&op->t[i].coeff);
    }
    op->len = 0;
}

static void dil_reserve(DilOp *op, size_t n) {
    if (n <= op->cap) return;
    size_t nc = op->cap ? op->cap * 2 : 8;
    while (nc < n) nc *= 2;
    op->t = xrealloc_ore(op->t, nc * sizeof(DilTerm));
    op->cap = nc;
}

static int dil_key_cmp(unsigned int d1, const mpq_t s1, unsigned int d2, const mpq_t s2) {
    if (d1 != d2) return (d1 < d2) ? -1 : 1;
    return mpq_cmp(s1, s2);
}

void dil_set(DilOp *dst, const DilOp *src) {
    if (dst == src) return;
    dil_zero(dst);
    dil_reserve(dst, src->len);
    for (size_t i = 0; i < src->len; i++) {
        dst->t[i].d_ord = src->t[i].d_ord;
        mpq_init(dst->t[i].scale);
        mpq_set(dst->t[i].scale, src->t[i].scale);
        er_init(&dst->t[i].coeff);
        er_set(&dst->t[i].coeff, &src->t[i].coeff);
    }
    dst->len = src->len;
}

void dil_add_term(DilOp *op, unsigned int d_ord, const mpq_t scale, const ExpRat *coeff) {
    if (er_is_zero(coeff)) return;
    size_t lo = 0, hi = op->len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int cmp = dil_key_cmp(op->t[mid].d_ord, op->t[mid].scale, d_ord, scale);
        if (cmp < 0) lo = mid + 1;
        else hi = mid;
    }
    if (lo < op->len && dil_key_cmp(op->t[lo].d_ord, op->t[lo].scale, d_ord, scale) == 0) {
        er_add(&op->t[lo].coeff, &op->t[lo].coeff, coeff);
        if (er_is_zero(&op->t[lo].coeff)) {
            mpq_clear(op->t[lo].scale);
            er_clear(&op->t[lo].coeff);
            if (lo + 1 < op->len) {
                memmove(&op->t[lo], &op->t[lo + 1], (op->len - lo - 1) * sizeof(DilTerm));
            }
            op->len--;
        }
        return;
    }
    dil_reserve(op, op->len + 1);
    if (lo < op->len) {
        memmove(&op->t[lo + 1], &op->t[lo], (op->len - lo) * sizeof(DilTerm));
    }
    op->t[lo].d_ord = d_ord;
    mpq_init(op->t[lo].scale);
    mpq_set(op->t[lo].scale, scale);
    er_init(&op->t[lo].coeff);
    er_set(&op->t[lo].coeff, coeff);
    op->len++;
}

int dil_is_zero(const DilOp *op) {
    return op->len == 0;
}

int dil_equal(const DilOp *a, const DilOp *b) {
    if (a->len != b->len) return 0;
    for (size_t i = 0; i < a->len; i++) {
        if (a->t[i].d_ord != b->t[i].d_ord) return 0;
        if (mpq_cmp(a->t[i].scale, b->t[i].scale) != 0) return 0;
        if (!er_equal(&a->t[i].coeff, &b->t[i].coeff)) return 0;
    }
    return 1;
}

void dil_add(DilOp *out, const DilOp *a, const DilOp *b) {
    DilOp res;
    dil_init(&res);
    dil_set(&res, a);
    for (size_t i = 0; i < b->len; i++) {
        dil_add_term(&res, b->t[i].d_ord, b->t[i].scale, &b->t[i].coeff);
    }
    dil_set(out, &res);
    dil_clear(&res);
}

void dil_right_mul_er(DilOp *out, const DilOp *a, const ExpRat *h) {
    if (dil_is_zero(a) || er_is_zero(h)) {
        dil_zero(out);
        return;
    }
    unsigned int max_i = 0;
    for (size_t k = 0; k < a->len; k++) {
        if (a->t[k].d_ord > max_i) max_i = a->t[k].d_ord;
    }
    ExpRat *hd = malloc((max_i + 1) * sizeof(ExpRat));
    if (!hd) { fprintf(stderr, "FATAL: OOM\n"); exit(2); }
    er_init(&hd[0]);
    er_set(&hd[0], h);
    for (unsigned int m = 1; m <= max_i; m++) {
        er_init(&hd[m]);
        er_deriv(&hd[m], &hd[m - 1]);
    }

    DilOp res;
    dil_init(&res);
    ExpRat dil_hm, prod;
    er_init(&dil_hm); er_init(&prod);
    mpq_t bc;
    mpq_init(bc);

    for (size_t k = 0; k < a->len; k++) {
        unsigned int i = a->t[k].d_ord;
        for (unsigned int m = 0; m <= i; m++) {
            if (er_is_zero(&hd[m])) continue;
            mpq_binom(bc, i, m);
            er_dilate(&dil_hm, &hd[m], a->t[k].scale);
            er_mul(&prod, &a->t[k].coeff, &dil_hm);
            er_scale_q(&prod, &prod, bc);
            dil_add_term(&res, i - m, a->t[k].scale, &prod);
        }
    }

    mpq_clear(bc);
    er_clear(&dil_hm); er_clear(&prod);
    for (unsigned int m = 0; m <= max_i; m++) er_clear(&hd[m]);
    free(hd);
    dil_set(out, &res);
    dil_clear(&res);
}

void dil_right_mul_S(DilOp *out, const DilOp *a, const mpq_t b) {
    if (dil_is_zero(a)) {
        dil_zero(out);
        return;
    }
    DilOp res;
    dil_init(&res);
    mpq_t ns, bi;
    mpq_init(ns); mpq_init(bi);
    ExpRat sc;
    er_init(&sc);
    for (size_t k = 0; k < a->len; k++) {
        mpq_mul(ns, a->t[k].scale, b);
        mpq_pow_ui(bi, b, a->t[k].d_ord);
        er_scale_q(&sc, &a->t[k].coeff, bi);
        dil_add_term(&res, a->t[k].d_ord, ns, &sc);
    }
    mpq_clear(ns); mpq_clear(bi);
    er_clear(&sc);
    dil_set(out, &res);
    dil_clear(&res);
}

void dil_right_mul_D(DilOp *out, const DilOp *a, unsigned int times) {
    if (dil_is_zero(a) || times == 0) {
        dil_set(out, a);
        return;
    }
    DilOp res;
    dil_init(&res);
    for (size_t k = 0; k < a->len; k++) {
        dil_add_term(&res, a->t[k].d_ord + times, a->t[k].scale, &a->t[k].coeff);
    }
    dil_set(out, &res);
    dil_clear(&res);
}

void dil_compose(DilOp *out, const DilOp *a, const DilOp *b) {
    if (dil_is_zero(a) || dil_is_zero(b)) {
        dil_zero(out);
        return;
    }
    DilOp res, part;
    dil_init(&res);
    dil_init(&part);
    for (size_t k = 0; k < b->len; k++) {
        dil_right_mul_er(&part, a, &b->t[k].coeff);
        dil_right_mul_S(&part, &part, b->t[k].scale);
        dil_right_mul_D(&part, &part, b->t[k].d_ord);
        dil_add(&res, &res, &part);
    }
    dil_clear(&part);
    dil_set(out, &res);
    dil_clear(&res);
}

void dil_apply_er(ExpRat *out, const DilOp *q, const ExpRat *r) {
    if (dil_is_zero(q) || er_is_zero(r)) {
        er_zero(out);
        return;
    }
    unsigned int max_i = 0;
    for (size_t k = 0; k < q->len; k++) {
        if (q->t[k].d_ord > max_i) max_i = q->t[k].d_ord;
    }
    ExpRat *rd = malloc((max_i + 1) * sizeof(ExpRat));
    if (!rd) { fprintf(stderr, "FATAL: OOM\n"); exit(2); }
    er_init(&rd[0]);
    er_set(&rd[0], r);
    for (unsigned int i = 1; i <= max_i; i++) {
        er_init(&rd[i]);
        er_deriv(&rd[i], &rd[i - 1]);
    }

    ExpRat res, dil_r, prod;
    er_init(&res); er_init(&dil_r); er_init(&prod);
    for (size_t k = 0; k < q->len; k++) {
        unsigned int i = q->t[k].d_ord;
        if (er_is_zero(&rd[i])) continue;
        er_dilate(&dil_r, &rd[i], q->t[k].scale);
        er_mul(&prod, &q->t[k].coeff, &dil_r);
        er_add(&res, &res, &prod);
    }
    er_clear(&dil_r); er_clear(&prod);
    for (unsigned int i = 0; i <= max_i; i++) er_clear(&rd[i]);
    free(rd);
    er_set(out, &res);
    er_clear(&res);
}

/* ==================== MahOp ==================== */

void mah_init(MahOp *op, unsigned long k) {
    op->k = k;
    op->t = NULL;
    op->len = 0;
    op->cap = 0;
}

void mah_clear(MahOp *op) {
    for (size_t i = 0; i < op->len; i++) {
        rat_clear(&op->t[i].coeff);
    }
    free(op->t);
    op->t = NULL;
    op->len = 0;
    op->cap = 0;
}

void mah_zero(MahOp *op) {
    for (size_t i = 0; i < op->len; i++) {
        rat_clear(&op->t[i].coeff);
    }
    op->len = 0;
}

static void mah_reserve(MahOp *op, size_t n) {
    if (n <= op->cap) return;
    size_t nc = op->cap ? op->cap * 2 : 8;
    while (nc < n) nc *= 2;
    op->t = xrealloc_ore(op->t, nc * sizeof(MahTerm));
    op->cap = nc;
}

static int mah_key_cmp(unsigned int d1, unsigned int s1, unsigned int d2, unsigned int s2) {
    if (d1 != d2) return (d1 < d2) ? -1 : 1;
    if (s1 != s2) return (s1 < s2) ? -1 : 1;
    return 0;
}

void mah_set(MahOp *dst, const MahOp *src) {
    if (dst == src) return;
    dst->k = src->k;
    mah_zero(dst);
    mah_reserve(dst, src->len);
    for (size_t i = 0; i < src->len; i++) {
        dst->t[i].d_ord = src->t[i].d_ord;
        dst->t[i].s_pow = src->t[i].s_pow;
        rat_init(&dst->t[i].coeff);
        rat_set(&dst->t[i].coeff, &src->t[i].coeff);
    }
    dst->len = src->len;
}

void mah_add_term(MahOp *op, unsigned int d_ord, unsigned int s_pow, const Rat *coeff) {
    if (rat_is_zero(coeff)) return;
    size_t lo = 0, hi = op->len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int cmp = mah_key_cmp(op->t[mid].d_ord, op->t[mid].s_pow, d_ord, s_pow);
        if (cmp < 0) lo = mid + 1;
        else hi = mid;
    }
    if (lo < op->len && mah_key_cmp(op->t[lo].d_ord, op->t[lo].s_pow, d_ord, s_pow) == 0) {
        rat_add(&op->t[lo].coeff, &op->t[lo].coeff, coeff);
        if (rat_is_zero(&op->t[lo].coeff)) {
            rat_clear(&op->t[lo].coeff);
            if (lo + 1 < op->len) {
                memmove(&op->t[lo], &op->t[lo + 1], (op->len - lo - 1) * sizeof(MahTerm));
            }
            op->len--;
        }
        return;
    }
    mah_reserve(op, op->len + 1);
    if (lo < op->len) {
        memmove(&op->t[lo + 1], &op->t[lo], (op->len - lo) * sizeof(MahTerm));
    }
    op->t[lo].d_ord = d_ord;
    op->t[lo].s_pow = s_pow;
    rat_init(&op->t[lo].coeff);
    rat_set(&op->t[lo].coeff, coeff);
    op->len++;
}

int mah_is_zero(const MahOp *op) {
    return op->len == 0;
}

int mah_equal(const MahOp *a, const MahOp *b) {
    if (a->k != b->k || a->len != b->len) return 0;
    for (size_t i = 0; i < a->len; i++) {
        if (a->t[i].d_ord != b->t[i].d_ord || a->t[i].s_pow != b->t[i].s_pow) return 0;
        if (!rat_equal(&a->t[i].coeff, &b->t[i].coeff)) return 0;
    }
    return 1;
}

void mah_add(MahOp *out, const MahOp *a, const MahOp *b) {
    MahOp res;
    mah_init(&res, a->k);
    mah_set(&res, a);
    for (size_t i = 0; i < b->len; i++) {
        mah_add_term(&res, b->t[i].d_ord, b->t[i].s_pow, &b->t[i].coeff);
    }
    mah_set(out, &res);
    mah_clear(&res);
}

void mah_left_mul_rat(MahOp *out, const MahOp *a, const Rat *c) {
    if (mah_is_zero(a) || rat_is_zero(c)) {
        mah_zero(out);
        return;
    }
    MahOp res;
    mah_init(&res, a->k);
    Rat prod;
    rat_init(&prod);
    for (size_t i = 0; i < a->len; i++) {
        rat_mul(&prod, c, &a->t[i].coeff);
        mah_add_term(&res, a->t[i].d_ord, a->t[i].s_pow, &prod);
    }
    rat_clear(&prod);
    mah_set(out, &res);
    mah_clear(&res);
}

void mah_left_mul_D(MahOp *out, const MahOp *a) {
    /* D * (c(x) sigma^m D^i) = c'(x) sigma^m D^i + c(x) * k^m * x^{k^m - 1} * sigma^m D^{i+1} */
    MahOp res;
    mah_init(&res, a->k);
    Rat dc, twist_r, prod;
    rat_init(&dc); rat_init(&twist_r); rat_init(&prod);
    Poly twist_p;
    poly_init(&twist_p);
    mpq_t qkm;
    mpq_init(qkm);

    for (size_t idx = 0; idx < a->len; idx++) {
        unsigned int i = a->t[idx].d_ord;
        unsigned int m = a->t[idx].s_pow;
        rat_deriv(&dc, &a->t[idx].coeff);
        mah_add_term(&res, i, m, &dc);

        unsigned long km = ipow_ul(a->k, m);
        poly_zero(&twist_p);
        mpq_set_ui(qkm, km, 1);
        poly_set_coeff_q(&twist_p, (size_t)(km - 1), qkm);
        rat_set_poly(&twist_r, &twist_p);
        rat_mul(&prod, &a->t[idx].coeff, &twist_r);
        mah_add_term(&res, i + 1, m, &prod);
    }

    mpq_clear(qkm);
    poly_clear(&twist_p);
    rat_clear(&dc); rat_clear(&twist_r); rat_clear(&prod);
    mah_set(out, &res);
    mah_clear(&res);
}

void mah_left_mul_sigma(MahOp *out, const MahOp *a, unsigned int r) {
    if (mah_is_zero(a) || r == 0) {
        mah_set(out, a);
        return;
    }
    unsigned long kr = ipow_ul(a->k, r);
    MahOp res;
    mah_init(&res, a->k);
    Rat sc;
    rat_init(&sc);
    for (size_t idx = 0; idx < a->len; idx++) {
        rat_subst_xk(&sc, &a->t[idx].coeff, kr);
        mah_add_term(&res, a->t[idx].d_ord, a->t[idx].s_pow + r, &sc);
    }
    rat_clear(&sc);
    mah_set(out, &res);
    mah_clear(&res);
}

void mah_right_mul_rat(MahOp *out, const MahOp *a, const Rat *h) {
    if (mah_is_zero(a) || rat_is_zero(h)) {
        mah_zero(out);
        return;
    }
    unsigned int max_i = 0;
    for (size_t idx = 0; idx < a->len; idx++) {
        if (a->t[idx].d_ord > max_i) max_i = a->t[idx].d_ord;
    }
    Rat *hd = malloc((max_i + 1) * sizeof(Rat));
    if (!hd) { fprintf(stderr, "FATAL: OOM\n"); exit(2); }
    rat_init(&hd[0]);
    rat_set(&hd[0], h);
    for (unsigned int i = 1; i <= max_i; i++) {
        rat_init(&hd[i]);
        rat_deriv(&hd[i], &hd[i - 1]);
    }

    MahOp res;
    mah_init(&res, a->k);
    Rat sub, prod;
    rat_init(&sub); rat_init(&prod);
    mpq_t bc;
    mpq_init(bc);

    for (size_t idx = 0; idx < a->len; idx++) {
        unsigned int i = a->t[idx].d_ord;
        unsigned int m = a->t[idx].s_pow;
        unsigned long km = ipow_ul(a->k, m);
        for (unsigned int j = 0; j <= i; j++) {
            if (rat_is_zero(&hd[i - j])) continue;
            mpq_binom(bc, i, j);
            rat_subst_xk(&sub, &hd[i - j], km);
            rat_mul(&prod, &a->t[idx].coeff, &sub);
            rat_scale_q(&prod, &prod, bc);
            mah_add_term(&res, j, m, &prod);
        }
    }

    mpq_clear(bc);
    rat_clear(&sub); rat_clear(&prod);
    for (unsigned int i = 0; i <= max_i; i++) rat_clear(&hd[i]);
    free(hd);
    mah_set(out, &res);
    mah_clear(&res);
}

void mah_right_mul_sigma(MahOp *out, const MahOp *a, unsigned int r) {
    if (mah_is_zero(a) || r == 0) {
        mah_set(out, a);
        return;
    }
    MahOp res, ds, part;
    mah_init(&res, a->k);
    mah_init(&ds, a->k);
    mah_init(&part, a->k);
    Rat one;
    rat_init(&one);
    rat_one(&one);

    for (size_t idx = 0; idx < a->len; idx++) {
        unsigned int i = a->t[idx].d_ord;
        unsigned int m = a->t[idx].s_pow;
        mah_zero(&ds);
        mah_add_term(&ds, 0, r, &one);
        for (unsigned int step = 0; step < i; step++) {
            mah_left_mul_D(&ds, &ds);
        }
        mah_left_mul_sigma(&part, &ds, m);
        mah_left_mul_rat(&part, &part, &a->t[idx].coeff);
        mah_add(&res, &res, &part);
    }

    rat_clear(&one);
    mah_clear(&ds);
    mah_clear(&part);
    mah_set(out, &res);
    mah_clear(&res);
}

void mah_right_mul_D(MahOp *out, const MahOp *a, unsigned int times) {
    if (mah_is_zero(a) || times == 0) {
        mah_set(out, a);
        return;
    }
    MahOp res;
    mah_init(&res, a->k);
    for (size_t idx = 0; idx < a->len; idx++) {
        mah_add_term(&res, a->t[idx].d_ord + times, a->t[idx].s_pow, &a->t[idx].coeff);
    }
    mah_set(out, &res);
    mah_clear(&res);
}

void mah_compose(MahOp *out, const MahOp *a, const MahOp *b) {
    if (mah_is_zero(a) || mah_is_zero(b)) {
        mah_zero(out);
        return;
    }
    MahOp res, part;
    mah_init(&res, a->k);
    mah_init(&part, a->k);
    for (size_t idx = 0; idx < b->len; idx++) {
        mah_right_mul_rat(&part, a, &b->t[idx].coeff);
        if (b->t[idx].s_pow > 0) mah_right_mul_sigma(&part, &part, b->t[idx].s_pow);
        if (b->t[idx].d_ord > 0) mah_right_mul_D(&part, &part, b->t[idx].d_ord);
        mah_add(&res, &res, &part);
    }
    mah_clear(&part);
    mah_set(out, &res);
    mah_clear(&res);
}

void mah_apply_rat(Rat *out, const MahOp *q, const Rat *r) {
    if (mah_is_zero(q) || rat_is_zero(r)) {
        rat_zero(out);
        return;
    }
    unsigned int max_i = 0;
    for (size_t idx = 0; idx < q->len; idx++) {
        if (q->t[idx].d_ord > max_i) max_i = q->t[idx].d_ord;
    }
    Rat *rd = malloc((max_i + 1) * sizeof(Rat));
    if (!rd) { fprintf(stderr, "FATAL: OOM\n"); exit(2); }
    rat_init(&rd[0]);
    rat_set(&rd[0], r);
    for (unsigned int i = 1; i <= max_i; i++) {
        rat_init(&rd[i]);
        rat_deriv(&rd[i], &rd[i - 1]);
    }

    Rat res, sub, prod;
    rat_init(&res); rat_init(&sub); rat_init(&prod);
    rat_zero(&res);
    for (size_t idx = 0; idx < q->len; idx++) {
        unsigned int i = q->t[idx].d_ord;
        unsigned int m = q->t[idx].s_pow;
        if (rat_is_zero(&rd[i])) continue;
        unsigned long km = ipow_ul(q->k, m);
        rat_subst_xk(&sub, &rd[i], km);
        rat_mul(&prod, &q->t[idx].coeff, &sub);
        rat_add(&res, &res, &prod);
    }
    rat_clear(&sub); rat_clear(&prod);
    for (unsigned int i = 0; i <= max_i; i++) rat_clear(&rd[i]);
    free(rd);
    rat_set(out, &res);
    rat_clear(&res);
}
