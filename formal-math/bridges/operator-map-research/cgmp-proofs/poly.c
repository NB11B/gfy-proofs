#include "poly.h"
#include <ctype.h>
#include <stdlib.h>
#include <string.h>

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) {
        fprintf(stderr, "FATAL: out of memory\n");
        exit(2);
    }
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1);
    if (!p) {
        fprintf(stderr, "FATAL: out of memory\n");
        exit(2);
    }
    return p;
}

int mpq_parse_exact(mpq_t out, const char *s) {
    if (!s || !*s) return 0;
    const char *p = s;
    while (isspace((unsigned char)*p)) p++;
    if (!*p) return 0;
    const char *start = p;
    if (*p == '+' || *p == '-') p++;
    if (!isdigit((unsigned char)*p)) return 0;
    while (isdigit((unsigned char)*p)) p++;
    if (*p == '/') {
        p++;
        if (!isdigit((unsigned char)*p)) return 0;
        while (isdigit((unsigned char)*p)) p++;
    }
    const char *end = p;
    while (isspace((unsigned char)*p)) p++;
    if (*p != '\0') return 0;

    size_t len = (size_t)(end - start);
    char *buf = xmalloc(len + 1);
    memcpy(buf, start, len);
    buf[len] = '\0';
    /* mpq_set_str rejects leading '+' */
    const char *num_s = (buf[0] == '+') ? buf + 1 : buf;
    if (mpq_set_str(out, num_s, 10) != 0) {
        free(buf);
        return 0;
    }
    free(buf);
    if (mpz_sgn(mpq_denref(out)) == 0) return 0;
    mpq_canonicalize(out);
    return 1;
}

void mpq_fprint_exact(FILE *fp, const mpq_t q) {
    mpz_out_str(fp, 10, mpq_numref(q));
    if (mpz_cmp_ui(mpq_denref(q), 1) != 0) {
        fputc('/', fp);
        mpz_out_str(fp, 10, mpq_denref(q));
    }
}

void poly_init(Poly *p) {
    p->c = NULL;
    p->len = 0;
    p->cap = 0;
}

void poly_clear(Poly *p) {
    for (size_t i = 0; i < p->cap; i++) {
        mpq_clear(p->c[i]);
    }
    free(p->c);
    p->c = NULL;
    p->len = 0;
    p->cap = 0;
}

void poly_reserve(Poly *p, size_t n) {
    if (n <= p->cap) return;
    size_t new_cap = p->cap ? p->cap * 2 : 8;
    while (new_cap < n) new_cap *= 2;
    p->c = xrealloc(p->c, new_cap * sizeof(mpq_t));
    for (size_t i = p->cap; i < new_cap; i++) {
        mpq_init(p->c[i]);
    }
    p->cap = new_cap;
}

void poly_zero(Poly *p) {
    p->len = 0;
}

void poly_trim(Poly *p) {
    while (p->len > 0 && mpq_sgn(p->c[p->len - 1]) == 0) {
        p->len--;
    }
}

int poly_is_zero(const Poly *p) {
    return p->len == 0;
}

long poly_deg(const Poly *p) {
    return (long)p->len - 1;
}

int poly_equal(const Poly *a, const Poly *b) {
    if (a->len != b->len) return 0;
    for (size_t i = 0; i < a->len; i++) {
        if (mpq_cmp(a->c[i], b->c[i]) != 0) return 0;
    }
    return 1;
}

void poly_set(Poly *dst, const Poly *src) {
    if (dst == src) return;
    poly_reserve(dst, src->len);
    for (size_t i = 0; i < src->len; i++) {
        mpq_set(dst->c[i], src->c[i]);
    }
    dst->len = src->len;
}

void poly_set_q(Poly *dst, const mpq_t q) {
    if (mpq_sgn(q) == 0) {
        dst->len = 0;
        return;
    }
    poly_reserve(dst, 1);
    mpq_set(dst->c[0], q);
    dst->len = 1;
}

void poly_set_si(Poly *dst, long num, unsigned long den) {
    mpq_t q;
    mpq_init(q);
    mpq_set_si(q, num, den);
    mpq_canonicalize(q);
    poly_set_q(dst, q);
    mpq_clear(q);
}

void poly_set_coeff_q(Poly *p, size_t deg, const mpq_t q) {
    if (deg >= p->len) {
        if (mpq_sgn(q) == 0) return;
        poly_reserve(p, deg + 1);
        for (size_t i = p->len; i < deg; i++) {
            mpq_set_ui(p->c[i], 0, 1);
        }
        mpq_set(p->c[deg], q);
        p->len = deg + 1;
    } else {
        mpq_set(p->c[deg], q);
        if (deg + 1 == p->len) poly_trim(p);
    }
}

void poly_neg(Poly *out, const Poly *a) {
    poly_reserve(out, a->len);
    for (size_t i = 0; i < a->len; i++) {
        mpq_neg(out->c[i], a->c[i]);
    }
    out->len = a->len;
}

void poly_add(Poly *out, const Poly *a, const Poly *b) {
    size_t n = a->len > b->len ? a->len : b->len;
    Poly res;
    poly_init(&res);
    poly_reserve(&res, n);
    for (size_t i = 0; i < n; i++) {
        if (i < a->len && i < b->len) {
            mpq_add(res.c[i], a->c[i], b->c[i]);
        } else if (i < a->len) {
            mpq_set(res.c[i], a->c[i]);
        } else {
            mpq_set(res.c[i], b->c[i]);
        }
    }
    res.len = n;
    poly_trim(&res);
    poly_set(out, &res);
    poly_clear(&res);
}

void poly_sub(Poly *out, const Poly *a, const Poly *b) {
    size_t n = a->len > b->len ? a->len : b->len;
    Poly res;
    poly_init(&res);
    poly_reserve(&res, n);
    for (size_t i = 0; i < n; i++) {
        if (i < a->len && i < b->len) {
            mpq_sub(res.c[i], a->c[i], b->c[i]);
        } else if (i < a->len) {
            mpq_set(res.c[i], a->c[i]);
        } else {
            mpq_neg(res.c[i], b->c[i]);
        }
    }
    res.len = n;
    poly_trim(&res);
    poly_set(out, &res);
    poly_clear(&res);
}

void poly_scale_q(Poly *out, const Poly *a, const mpq_t s) {
    if (mpq_sgn(s) == 0 || a->len == 0) {
        poly_zero(out);
        return;
    }
    poly_reserve(out, a->len);
    for (size_t i = 0; i < a->len; i++) {
        mpq_mul(out->c[i], a->c[i], s);
    }
    out->len = a->len;
    poly_trim(out);
}

void poly_mul(Poly *out, const Poly *a, const Poly *b) {
    if (a->len == 0 || b->len == 0) {
        poly_zero(out);
        return;
    }
    size_t n = a->len + b->len - 1;
    Poly res;
    poly_init(&res);
    poly_reserve(&res, n);
    for (size_t i = 0; i < n; i++) mpq_set_ui(res.c[i], 0, 1);
    mpq_t prod;
    mpq_init(prod);
    for (size_t i = 0; i < a->len; i++) {
        if (mpq_sgn(a->c[i]) == 0) continue;
        for (size_t j = 0; j < b->len; j++) {
            if (mpq_sgn(b->c[j]) == 0) continue;
            mpq_mul(prod, a->c[i], b->c[j]);
            mpq_add(res.c[i + j], res.c[i + j], prod);
        }
    }
    mpq_clear(prod);
    res.len = n;
    poly_trim(&res);
    poly_set(out, &res);
    poly_clear(&res);
}

void poly_deriv(Poly *out, const Poly *a) {
    if (a->len <= 1) {
        poly_zero(out);
        return;
    }
    Poly res;
    poly_init(&res);
    poly_reserve(&res, a->len - 1);
    mpq_t k;
    mpq_init(k);
    for (size_t i = 1; i < a->len; i++) {
        mpq_set_ui(k, i, 1);
        mpq_mul(res.c[i - 1], a->c[i], k);
    }
    mpq_clear(k);
    res.len = a->len - 1;
    poly_trim(&res);
    poly_set(out, &res);
    poly_clear(&res);
}

void poly_divrem(Poly *q, Poly *r, const Poly *a, const Poly *b) {
    if (b->len == 0) {
        fprintf(stderr, "FATAL: polynomial division by zero\n");
        exit(2);
    }
    Poly rem, quo;
    poly_init(&rem);
    poly_init(&quo);
    poly_set(&rem, a);
    if (rem.len >= b->len) {
        size_t qlen = rem.len - b->len + 1;
        poly_reserve(&quo, qlen);
        for (size_t i = 0; i < qlen; i++) mpq_set_ui(quo.c[i], 0, 1);
        quo.len = qlen;

        mpq_t lead_b, factor, tmp;
        mpq_init(lead_b);
        mpq_init(factor);
        mpq_init(tmp);
        mpq_set(lead_b, b->c[b->len - 1]);

        while (rem.len >= b->len) {
            size_t shift = rem.len - b->len;
            mpq_div(factor, rem.c[rem.len - 1], lead_b);
            mpq_set(quo.c[shift], factor);
            for (size_t j = 0; j < b->len; j++) {
                mpq_mul(tmp, factor, b->c[j]);
                mpq_sub(rem.c[shift + j], rem.c[shift + j], tmp);
            }
            poly_trim(&rem);
        }
        poly_trim(&quo);
        mpq_clear(lead_b);
        mpq_clear(factor);
        mpq_clear(tmp);
    }
    if (q) poly_set(q, &quo);
    if (r) poly_set(r, &rem);
    poly_clear(&rem);
    poly_clear(&quo);
}

void poly_make_monic(Poly *p) {
    poly_trim(p);
    if (p->len == 0) return;
    mpq_t inv;
    mpq_init(inv);
    mpq_inv(inv, p->c[p->len - 1]);
    for (size_t i = 0; i < p->len; i++) {
        mpq_mul(p->c[i], p->c[i], inv);
    }
    mpq_clear(inv);
}

void poly_gcd(Poly *g, const Poly *a, const Poly *b) {
    Poly x, y, r;
    poly_init(&x);
    poly_init(&y);
    poly_init(&r);
    poly_set(&x, a);
    poly_set(&y, b);
    poly_make_monic(&x);
    poly_make_monic(&y);
    while (!poly_is_zero(&y)) {
        poly_divrem(NULL, &r, &x, &y);
        poly_make_monic(&r);
        poly_set(&x, &y);
        poly_set(&y, &r);
    }
    poly_make_monic(&x);
    poly_set(g, &x);
    poly_clear(&x);
    poly_clear(&y);
    poly_clear(&r);
}

void poly_subst_ax(Poly *out, const Poly *p, const mpq_t a) {
    if (p->len == 0) {
        poly_zero(out);
        return;
    }
    Poly res;
    poly_init(&res);
    poly_reserve(&res, p->len);
    mpq_t pow_a;
    mpq_init(pow_a);
    mpq_set_ui(pow_a, 1, 1);
    for (size_t i = 0; i < p->len; i++) {
        mpq_mul(res.c[i], p->c[i], pow_a);
        mpq_mul(pow_a, pow_a, a);
    }
    mpq_clear(pow_a);
    res.len = p->len;
    poly_trim(&res);
    poly_set(out, &res);
    poly_clear(&res);
}

void poly_subst_xk(Poly *out, const Poly *p, unsigned long k) {
    if (p->len == 0) {
        poly_zero(out);
        return;
    }
    if (k == 0) {
        mpq_t s;
        mpq_init(s);
        mpq_set_ui(s, 0, 1);
        for (size_t i = 0; i < p->len; i++) mpq_add(s, s, p->c[i]);
        poly_set_q(out, s);
        mpq_clear(s);
        return;
    }
    size_t n = (p->len - 1) * k + 1;
    Poly res;
    poly_init(&res);
    poly_reserve(&res, n);
    for (size_t i = 0; i < n; i++) mpq_set_ui(res.c[i], 0, 1);
    for (size_t i = 0; i < p->len; i++) {
        mpq_set(res.c[i * k], p->c[i]);
    }
    res.len = n;
    poly_trim(&res);
    poly_set(out, &res);
    poly_clear(&res);
}

void poly_eval_q(mpq_t out, const Poly *p, const mpq_t x0) {
    mpq_t acc;
    mpq_init(acc);
    mpq_set_ui(acc, 0, 1);
    for (size_t i = p->len; i > 0; i--) {
        mpq_mul(acc, acc, x0);
        mpq_add(acc, acc, p->c[i - 1]);
    }
    mpq_set(out, acc);
    mpq_clear(acc);
}

void poly_fprint(FILE *fp, const Poly *p, const char *var) {
    if (p->len == 0) {
        fputc('0', fp);
        return;
    }
    int first = 1;
    for (size_t i = p->len; i > 0; i--) {
        size_t d = i - 1;
        int sgn = mpq_sgn(p->c[d]);
        if (sgn == 0) continue;
        if (!first) {
            fputs(sgn > 0 ? " + " : " - ", fp);
        } else if (sgn < 0) {
            fputc('-', fp);
        }
        mpq_t absv;
        mpq_init(absv);
        mpq_abs(absv, p->c[d]);
        int is_one = (mpq_cmp_ui(absv, 1, 1) == 0);
        if (d == 0 || !is_one) {
            mpq_fprint_exact(fp, absv);
            if (d > 0) fputc('*', fp);
        }
        if (d == 1) {
            fputs(var, fp);
        } else if (d > 1) {
            fprintf(fp, "%s^%zu", var, d);
        }
        mpq_clear(absv);
        first = 0;
    }
}

/* ==================== Rat ==================== */

void rat_init(Rat *r) {
    poly_init(&r->num);
    poly_init(&r->den);
    poly_set_si(&r->den, 1, 1);
}

void rat_clear(Rat *r) {
    poly_clear(&r->num);
    poly_clear(&r->den);
}

void rat_zero(Rat *r) {
    poly_zero(&r->num);
    poly_set_si(&r->den, 1, 1);
}

void rat_one(Rat *r) {
    poly_set_si(&r->num, 1, 1);
    poly_set_si(&r->den, 1, 1);
}

void rat_set(Rat *dst, const Rat *src) {
    if (dst == src) return;
    poly_set(&dst->num, &src->num);
    poly_set(&dst->den, &src->den);
}

void rat_set_q(Rat *dst, const mpq_t q) {
    poly_set_q(&dst->num, q);
    poly_set_si(&dst->den, 1, 1);
}

void rat_set_si(Rat *dst, long num, unsigned long den) {
    poly_set_si(&dst->num, num, den);
    poly_set_si(&dst->den, 1, 1);
}

void rat_set_poly(Rat *dst, const Poly *p) {
    poly_set(&dst->num, p);
    poly_set_si(&dst->den, 1, 1);
}

void rat_normalize(Rat *r) {
    poly_trim(&r->num);
    poly_trim(&r->den);
    if (poly_is_zero(&r->den)) {
        fprintf(stderr, "FATAL: zero denominator in Rat\n");
        exit(2);
    }
    if (poly_is_zero(&r->num)) {
        poly_set_si(&r->den, 1, 1);
        return;
    }
    /* Make den monic first */
    mpq_t inv;
    mpq_init(inv);
    mpq_inv(inv, r->den.c[r->den.len - 1]);
    poly_scale_q(&r->num, &r->num, inv);
    poly_scale_q(&r->den, &r->den, inv);
    mpq_clear(inv);

    if (r->den.len > 1) {
        Poly g, qn, qd;
        poly_init(&g);
        poly_init(&qn);
        poly_init(&qd);
        poly_gcd(&g, &r->num, &r->den);
        if (g.len > 1) {
            poly_divrem(&qn, NULL, &r->num, &g);
            poly_divrem(&qd, NULL, &r->den, &g);
            poly_set(&r->num, &qn);
            poly_set(&r->den, &qd);
            /* Re-normalize den monic */
            mpq_t inv2;
            mpq_init(inv2);
            mpq_inv(inv2, r->den.c[r->den.len - 1]);
            poly_scale_q(&r->num, &r->num, inv2);
            poly_scale_q(&r->den, &r->den, inv2);
            mpq_clear(inv2);
        }
        poly_clear(&g);
        poly_clear(&qn);
        poly_clear(&qd);
    }
}

void rat_set_frac(Rat *dst, const Poly *num, const Poly *den) {
    poly_set(&dst->num, num);
    poly_set(&dst->den, den);
    rat_normalize(dst);
}

int rat_is_zero(const Rat *r) {
    return poly_is_zero(&r->num);
}

int rat_equal(const Rat *a, const Rat *b) {
    return poly_equal(&a->num, &b->num) && poly_equal(&a->den, &b->den);
}

void rat_neg(Rat *out, const Rat *a) {
    poly_neg(&out->num, &a->num);
    poly_set(&out->den, &a->den);
}

void rat_add(Rat *out, const Rat *a, const Rat *b) {
    if (rat_is_zero(a)) { rat_set(out, b); return; }
    if (rat_is_zero(b)) { rat_set(out, a); return; }
    Poly t1, t2, num, den;
    poly_init(&t1); poly_init(&t2); poly_init(&num); poly_init(&den);
    if (poly_equal(&a->den, &b->den)) {
        poly_add(&num, &a->num, &b->num);
        poly_set(&den, &a->den);
    } else {
        poly_mul(&t1, &a->num, &b->den);
        poly_mul(&t2, &b->num, &a->den);
        poly_add(&num, &t1, &t2);
        poly_mul(&den, &a->den, &b->den);
    }
    rat_set_frac(out, &num, &den);
    poly_clear(&t1); poly_clear(&t2); poly_clear(&num); poly_clear(&den);
}

void rat_sub(Rat *out, const Rat *a, const Rat *b) {
    if (rat_is_zero(b)) { rat_set(out, a); return; }
    if (rat_is_zero(a)) { rat_neg(out, b); return; }
    Poly t1, t2, num, den;
    poly_init(&t1); poly_init(&t2); poly_init(&num); poly_init(&den);
    if (poly_equal(&a->den, &b->den)) {
        poly_sub(&num, &a->num, &b->num);
        poly_set(&den, &a->den);
    } else {
        poly_mul(&t1, &a->num, &b->den);
        poly_mul(&t2, &b->num, &a->den);
        poly_sub(&num, &t1, &t2);
        poly_mul(&den, &a->den, &b->den);
    }
    rat_set_frac(out, &num, &den);
    poly_clear(&t1); poly_clear(&t2); poly_clear(&num); poly_clear(&den);
}

void rat_mul(Rat *out, const Rat *a, const Rat *b) {
    if (rat_is_zero(a) || rat_is_zero(b)) {
        rat_zero(out);
        return;
    }
    Poly num, den;
    poly_init(&num); poly_init(&den);
    poly_mul(&num, &a->num, &b->num);
    poly_mul(&den, &a->den, &b->den);
    rat_set_frac(out, &num, &den);
    poly_clear(&num); poly_clear(&den);
}

void rat_div(Rat *out, const Rat *a, const Rat *b) {
    if (rat_is_zero(b)) {
        fprintf(stderr, "FATAL: rational division by zero\n");
        exit(2);
    }
    if (rat_is_zero(a)) {
        rat_zero(out);
        return;
    }
    Poly num, den;
    poly_init(&num); poly_init(&den);
    poly_mul(&num, &a->num, &b->den);
    poly_mul(&den, &a->den, &b->num);
    rat_set_frac(out, &num, &den);
    poly_clear(&num); poly_clear(&den);
}

void rat_scale_q(Rat *out, const Rat *a, const mpq_t s) {
    if (mpq_sgn(s) == 0 || rat_is_zero(a)) {
        rat_zero(out);
        return;
    }
    poly_scale_q(&out->num, &a->num, s);
    poly_set(&out->den, &a->den);
}

void rat_deriv(Rat *out, const Rat *a) {
    if (rat_is_zero(a)) {
        rat_zero(out);
        return;
    }
    if (a->den.len == 1) {
        Poly dn;
        poly_init(&dn);
        poly_deriv(&dn, &a->num);
        rat_set_poly(out, &dn);
        poly_clear(&dn);
        return;
    }
    Poly dn, dd, t1, t2, num, den;
    poly_init(&dn); poly_init(&dd); poly_init(&t1); poly_init(&t2);
    poly_init(&num); poly_init(&den);
    poly_deriv(&dn, &a->num);
    poly_deriv(&dd, &a->den);
    poly_mul(&t1, &dn, &a->den);
    poly_mul(&t2, &a->num, &dd);
    poly_sub(&num, &t1, &t2);
    poly_mul(&den, &a->den, &a->den);
    rat_set_frac(out, &num, &den);
    poly_clear(&dn); poly_clear(&dd); poly_clear(&t1); poly_clear(&t2);
    poly_clear(&num); poly_clear(&den);
}

void rat_subst_ax(Rat *out, const Rat *r, const mpq_t a) {
    if (rat_is_zero(r)) {
        rat_zero(out);
        return;
    }
    Poly num, den;
    poly_init(&num); poly_init(&den);
    poly_subst_ax(&num, &r->num, a);
    poly_subst_ax(&den, &r->den, a);
    rat_set_frac(out, &num, &den);
    poly_clear(&num); poly_clear(&den);
}

void rat_subst_xk(Rat *out, const Rat *r, unsigned long k) {
    if (rat_is_zero(r)) {
        rat_zero(out);
        return;
    }
    Poly num, den;
    poly_init(&num); poly_init(&den);
    poly_subst_xk(&num, &r->num, k);
    poly_subst_xk(&den, &r->den, k);
    rat_set_frac(out, &num, &den);
    poly_clear(&num); poly_clear(&den);
}

void rat_fprint(FILE *fp, const Rat *r, const char *var) {
    if (r->den.len == 1) {
        poly_fprint(fp, &r->num, var);
    } else {
        fputc('(', fp);
        poly_fprint(fp, &r->num, var);
        fputs(")/(", fp);
        poly_fprint(fp, &r->den, var);
        fputc(')', fp);
    }
}
