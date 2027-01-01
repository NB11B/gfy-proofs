#ifndef CGMP_POLY_H
#define CGMP_POLY_H

#include <stdio.h>
#include <stddef.h>
#include <gmp.h>

/* Dense univariate polynomial over Q: sum_{i=0}^{len-1} c[i] * x^i.
 * Invariant: len == 0 represents 0; if len > 0 then c[len-1] != 0. */
typedef struct {
    mpq_t *c;
    size_t len;
    size_t cap;
} Poly;

/* Canonical rational function num / den in Q(x).
 * Invariant: den is monic, gcd(num, den) = 1; if num == 0 then den == 1. */
typedef struct {
    Poly num;
    Poly den;
} Rat;

/* Exact mpq parsing / printing (no floating point). */
int mpq_parse_exact(mpq_t out, const char *s);
void mpq_fprint_exact(FILE *fp, const mpq_t q);

/* Poly lifecycle & helpers */
void poly_init(Poly *p);
void poly_clear(Poly *p);
void poly_zero(Poly *p);
void poly_reserve(Poly *p, size_t n);
void poly_trim(Poly *p);
int  poly_is_zero(const Poly *p);
long poly_deg(const Poly *p);
int  poly_equal(const Poly *a, const Poly *b);
void poly_set(Poly *dst, const Poly *src);
void poly_set_q(Poly *dst, const mpq_t q);
void poly_set_si(Poly *dst, long num, unsigned long den);
void poly_set_coeff_q(Poly *p, size_t deg, const mpq_t q);

/* Poly arithmetic */
void poly_neg(Poly *out, const Poly *a);
void poly_add(Poly *out, const Poly *a, const Poly *b);
void poly_sub(Poly *out, const Poly *a, const Poly *b);
void poly_scale_q(Poly *out, const Poly *a, const mpq_t s);
void poly_mul(Poly *out, const Poly *a, const Poly *b);
void poly_deriv(Poly *out, const Poly *a);
void poly_divrem(Poly *q, Poly *r, const Poly *a, const Poly *b);
void poly_make_monic(Poly *p);
void poly_gcd(Poly *g, const Poly *a, const Poly *b);
void poly_subst_ax(Poly *out, const Poly *p, const mpq_t a);
void poly_subst_xk(Poly *out, const Poly *p, unsigned long k);
void poly_eval_q(mpq_t out, const Poly *p, const mpq_t x0);
void poly_fprint(FILE *fp, const Poly *p, const char *var);

/* Rat lifecycle & arithmetic */
void rat_init(Rat *r);
void rat_clear(Rat *r);
void rat_zero(Rat *r);
void rat_one(Rat *r);
void rat_set(Rat *dst, const Rat *src);
void rat_set_q(Rat *dst, const mpq_t q);
void rat_set_si(Rat *dst, long num, unsigned long den);
void rat_set_poly(Rat *dst, const Poly *p);
void rat_set_frac(Rat *dst, const Poly *num, const Poly *den);
void rat_normalize(Rat *r);
int  rat_is_zero(const Rat *r);
int  rat_equal(const Rat *a, const Rat *b);

void rat_neg(Rat *out, const Rat *a);
void rat_add(Rat *out, const Rat *a, const Rat *b);
void rat_sub(Rat *out, const Rat *a, const Rat *b);
void rat_mul(Rat *out, const Rat *a, const Rat *b);
void rat_div(Rat *out, const Rat *a, const Rat *b);
void rat_scale_q(Rat *out, const Rat *a, const mpq_t s);
void rat_deriv(Rat *out, const Rat *a);
void rat_subst_ax(Rat *out, const Rat *r, const mpq_t a);
void rat_subst_xk(Rat *out, const Rat *r, unsigned long k);
void rat_fprint(FILE *fp, const Rat *r, const char *var);

#endif /* CGMP_POLY_H */
