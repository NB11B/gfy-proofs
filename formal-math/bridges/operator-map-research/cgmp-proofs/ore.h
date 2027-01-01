#ifndef CGMP_ORE_H
#define CGMP_ORE_H

#include "poly.h"

/* ==================== ExpRat: sum_{r in Q} f_r(x) * e^{r*x} ==================== */
typedef struct {
    mpq_t rate;
    Rat coeff;
} ExpTerm;

typedef struct {
    ExpTerm *t;
    size_t len;
    size_t cap;
} ExpRat;

void er_init(ExpRat *e);
void er_clear(ExpRat *e);
void er_zero(ExpRat *e);
void er_set(ExpRat *dst, const ExpRat *src);
void er_set_rat(ExpRat *dst, const Rat *r);
void er_add_term(ExpRat *e, const mpq_t rate, const Rat *coeff);
int  er_is_zero(const ExpRat *e);
int  er_equal(const ExpRat *a, const ExpRat *b);
void er_add(ExpRat *out, const ExpRat *a, const ExpRat *b);
void er_sub(ExpRat *out, const ExpRat *a, const ExpRat *b);
void er_scale_q(ExpRat *out, const ExpRat *a, const mpq_t s);
void er_mul(ExpRat *out, const ExpRat *a, const ExpRat *b);
void er_deriv(ExpRat *out, const ExpRat *a);
void er_dilate(ExpRat *out, const ExpRat *a, const mpq_t s);

/* ==================== DilOp: sum_{(i, s)} c_{i,s} * S_s * D^i ==================== */
typedef struct {
    unsigned int d_ord;
    mpq_t scale;
    ExpRat coeff;
} DilTerm;

typedef struct {
    DilTerm *t;
    size_t len;
    size_t cap;
} DilOp;

void dil_init(DilOp *op);
void dil_clear(DilOp *op);
void dil_zero(DilOp *op);
void dil_set(DilOp *dst, const DilOp *src);
void dil_add_term(DilOp *op, unsigned int d_ord, const mpq_t scale, const ExpRat *coeff);
int  dil_is_zero(const DilOp *op);
int  dil_equal(const DilOp *a, const DilOp *b);
void dil_add(DilOp *out, const DilOp *a, const DilOp *b);
void dil_right_mul_er(DilOp *out, const DilOp *a, const ExpRat *h);
void dil_right_mul_S(DilOp *out, const DilOp *a, const mpq_t b);
void dil_right_mul_D(DilOp *out, const DilOp *a, unsigned int times);
void dil_compose(DilOp *out, const DilOp *a, const DilOp *b);
void dil_apply_er(ExpRat *out, const DilOp *q, const ExpRat *r);

/* ==================== MahOp: sum_{(i, m)} c_{i,m}(x) * sigma_k^m * D^i ==================== */
typedef struct {
    unsigned int d_ord;
    unsigned int s_pow;
    Rat coeff;
} MahTerm;

typedef struct {
    unsigned long k;
    MahTerm *t;
    size_t len;
    size_t cap;
} MahOp;

void mah_init(MahOp *op, unsigned long k);
void mah_clear(MahOp *op);
void mah_zero(MahOp *op);
void mah_set(MahOp *dst, const MahOp *src);
void mah_add_term(MahOp *op, unsigned int d_ord, unsigned int s_pow, const Rat *coeff);
int  mah_is_zero(const MahOp *op);
int  mah_equal(const MahOp *a, const MahOp *b);
void mah_add(MahOp *out, const MahOp *a, const MahOp *b);
void mah_left_mul_rat(MahOp *out, const MahOp *a, const Rat *c);
void mah_left_mul_D(MahOp *out, const MahOp *a);
void mah_left_mul_sigma(MahOp *out, const MahOp *a, unsigned int r);
void mah_right_mul_rat(MahOp *out, const MahOp *a, const Rat *h);
void mah_right_mul_sigma(MahOp *out, const MahOp *a, unsigned int r);
void mah_right_mul_D(MahOp *out, const MahOp *a, unsigned int times);
void mah_compose(MahOp *out, const MahOp *a, const MahOp *b);
void mah_apply_rat(Rat *out, const MahOp *q, const Rat *r);

#endif /* CGMP_ORE_H */
