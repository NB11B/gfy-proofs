#include "poly.h"
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_BASES 16
#define MAX_ODES  32
#define MAX_ORDER 32
#define MAX_K     32
#define TOK_BUF   65536

typedef struct {
    char name[64];
    mpq_t alpha, beta, gamma;
    Poly c[3]; /* c[0] + c[1]*D + c[2]*D^2 */
    Rat A, B;  /* y'' = A*y' + B*y */
    int proved;
} HypergeomBase;

typedef struct {
    char name[64];
    int order;
    Poly c[MAX_ORDER + 1];
    int proved;
} ProvedODE;

static HypergeomBase g_bases[MAX_BASES];
static int g_nbases = 0;

static ProvedODE g_odes[MAX_ODES];
static int g_nodes = 0;

static int next_tok(FILE *fp, char *buf, size_t bufsz) {
    int ch;
    for (;;) {
        ch = fgetc(fp);
        if (ch == EOF) return 0;
        if (ch == '#') {
            while ((ch = fgetc(fp)) != EOF && ch != '\n') {}
            continue;
        }
        if (!isspace(ch)) break;
    }
    size_t i = 0;
    while (ch != EOF && !isspace(ch)) {
        if (ch == '#') {
            ungetc(ch, fp);
            break;
        }
        if (i + 1 >= bufsz) {
            fprintf(stderr, "PARSE ERROR: token too long\n");
            return -1;
        }
        buf[i++] = (char)ch;
        ch = fgetc(fp);
    }
    buf[i] = '\0';
    return 1;
}

static int expect_tok(FILE *fp, char *buf, size_t bufsz) {
    int r = next_tok(fp, buf, bufsz);
    if (r <= 0) {
        fprintf(stderr, "PARSE ERROR: unexpected EOF\n");
        return 0;
    }
    return 1;
}

static int parse_int(const char *s, long *out) {
    if (!s || !*s) return 0;
    char *end = NULL;
    long v = strtol(s, &end, 10);
    if (*end != '\0') return 0;
    *out = v;
    return 1;
}

static int read_poly(FILE *fp, Poly *p) {
    char tok[TOK_BUF];
    if (!expect_tok(fp, tok, sizeof(tok))) return 0;
    long deg = -2;
    if (!parse_int(tok, &deg) || deg < -1 || deg > 1000) {
        fprintf(stderr, "PARSE ERROR: invalid polynomial degree '%s'\n", tok);
        return 0;
    }
    poly_zero(p);
    if (deg == -1) return 1;
    mpq_t q;
    mpq_init(q);
    for (long i = 0; i <= deg; i++) {
        if (!expect_tok(fp, tok, sizeof(tok))) {
            mpq_clear(q);
            return 0;
        }
        if (!mpq_parse_exact(q, tok)) {
            fprintf(stderr, "PARSE ERROR: invalid rational '%s'\n", tok);
            mpq_clear(q);
            return 0;
        }
        poly_set_coeff_q(p, (size_t)i, q);
    }
    mpq_clear(q);
    poly_trim(p);
    return 1;
}

static int read_rat(FILE *fp, Rat *r) {
    char tok[TOK_BUF];
    Poly num, den;
    poly_init(&num);
    poly_init(&den);
    if (!expect_tok(fp, tok, sizeof(tok)) || strcmp(tok, "NUM") != 0) {
        fprintf(stderr, "PARSE ERROR: expected NUM, got '%s'\n", tok);
        goto fail;
    }
    if (!read_poly(fp, &num)) goto fail;
    if (!expect_tok(fp, tok, sizeof(tok)) || strcmp(tok, "DEN") != 0) {
        fprintf(stderr, "PARSE ERROR: expected DEN, got '%s'\n", tok);
        goto fail;
    }
    if (!read_poly(fp, &den)) goto fail;
    if (poly_is_zero(&den)) {
        fprintf(stderr, "PARSE ERROR: zero denominator in RAT\n");
        goto fail;
    }
    rat_set_frac(r, &num, &den);
    poly_clear(&num);
    poly_clear(&den);
    return 1;
fail:
    poly_clear(&num);
    poly_clear(&den);
    return 0;
}

/* Part 1(a): Prove that y(t) = sum_{n>=0} a_n t^n with a_0 = 1 and
 * (gamma + n)(n + 1) a_{n+1} = (alpha + n)(beta + n) a_n
 * satisfies c[2](t) y'' + c[1](t) y' + c[0](t) y = 0 for ALL n >= 0. */
static int check_hypergeom(HypergeomBase *b) {
    /* Structural requirements: deg c[2] <= 2, c[2](0) == 0, deg c[1] <= 1, deg c[0] <= 0, c[2] != 0 */
    if (poly_is_zero(&b->c[2])) {
        fprintf(stderr, "FAIL [%s]: leading coeff c[2] is 0\n", b->name);
        return 0;
    }
    if (poly_deg(&b->c[2]) > 2 || poly_deg(&b->c[1]) > 1 || poly_deg(&b->c[0]) > 0) {
        fprintf(stderr, "FAIL [%s]: unexpected coefficient degrees\n", b->name);
        return 0;
    }
    if (b->c[2].len > 0 && mpq_sgn(b->c[2].c[0]) != 0) {
        fprintf(stderr, "FAIL [%s]: c[2](0) != 0 (introduces a_{n+2} term)\n", b->name);
        return 0;
    }
    /* Check gamma is not a non-positive integer (denominator (gamma+n)(n+1) != 0 for all n >= 0) */
    if (mpz_cmp_ui(mpq_denref(b->gamma), 1) == 0 && mpz_sgn(mpq_numref(b->gamma)) <= 0) {
        fprintf(stderr, "FAIL [%s]: gamma is non-positive integer\n", b->name);
        return 0;
    }

    mpq_t p21, p22, p10, p11, p00;
    mpq_init(p21); mpq_init(p22); mpq_init(p10); mpq_init(p11); mpq_init(p00);
    if (b->c[2].len > 1) mpq_set(p21, b->c[2].c[1]);
    if (b->c[2].len > 2) mpq_set(p22, b->c[2].c[2]);
    if (b->c[1].len > 0) mpq_set(p10, b->c[1].c[0]);
    if (b->c[1].len > 1) mpq_set(p11, b->c[1].c[1]);
    if (b->c[0].len > 0) mpq_set(p00, b->c[0].c[0]);

    /* U(n) = p21 * n*(n+1) + p10 * (n+1) = p10 + (p21 + p10)*n + p21*n^2 */
    Poly U, V;
    poly_init(&U);
    poly_init(&V);
    mpq_t tmp;
    mpq_init(tmp);

    poly_set_coeff_q(&U, 0, p10);
    mpq_add(tmp, p21, p10);
    poly_set_coeff_q(&U, 1, tmp);
    poly_set_coeff_q(&U, 2, p21);

    /* V(n) = p22 * n*(n-1) + p11 * n + p00 = p00 + (p11 - p22)*n + p22*n^2 */
    poly_set_coeff_q(&V, 0, p00);
    mpq_sub(tmp, p11, p22);
    poly_set_coeff_q(&V, 1, tmp);
    poly_set_coeff_q(&V, 2, p22);

    /* Explicit n = 0 boundary check: a_0 = 1, a_1 = alpha*beta/gamma, check U(0)*a_1 + V(0)*a_0 == 0 */
    mpq_t a0, a1, n0, u0, v0, lhs0;
    mpq_init(a0); mpq_init(a1); mpq_init(n0); mpq_init(u0); mpq_init(v0); mpq_init(lhs0);
    mpq_set_ui(a0, 1, 1);
    mpq_mul(a1, b->alpha, b->beta);
    mpq_div(a1, a1, b->gamma);
    mpq_set_ui(n0, 0, 1);
    poly_eval_q(u0, &U, n0);
    poly_eval_q(v0, &V, n0);
    mpq_mul(lhs0, u0, a1);
    mpq_mul(tmp, v0, a0);
    mpq_add(lhs0, lhs0, tmp);
    int n0_ok = (mpq_sgn(lhs0) == 0);

    /* Build (alpha + n)*(beta + n) and (gamma + n)*(n + 1) in Q[n] */
    Poly pa, pb, pg, pn1, num_rec, den_rec, term1, term2, W;
    poly_init(&pa); poly_init(&pb); poly_init(&pg); poly_init(&pn1);
    poly_init(&num_rec); poly_init(&den_rec);
    poly_init(&term1); poly_init(&term2); poly_init(&W);

    mpq_t one;
    mpq_init(one);
    mpq_set_ui(one, 1, 1);

    poly_set_coeff_q(&pa, 0, b->alpha); poly_set_coeff_q(&pa, 1, one);
    poly_set_coeff_q(&pb, 0, b->beta);  poly_set_coeff_q(&pb, 1, one);
    poly_set_coeff_q(&pg, 0, b->gamma); poly_set_coeff_q(&pg, 1, one);
    poly_set_coeff_q(&pn1, 0, one);     poly_set_coeff_q(&pn1, 1, one);

    poly_mul(&num_rec, &pa, &pb);
    poly_mul(&den_rec, &pg, &pn1);

    poly_mul(&term1, &U, &num_rec);
    poly_mul(&term2, &V, &den_rec);
    poly_add(&W, &term1, &term2);

    int all_n_ok = poly_is_zero(&W);

    /* Compute A = -c[1]/c[2], B = -c[0]/c[2] */
    Poly neg_c1, neg_c0;
    poly_init(&neg_c1); poly_init(&neg_c0);
    poly_neg(&neg_c1, &b->c[1]);
    poly_neg(&neg_c0, &b->c[0]);
    rat_set_frac(&b->A, &neg_c1, &b->c[2]);
    rat_set_frac(&b->B, &neg_c0, &b->c[2]);
    poly_clear(&neg_c1); poly_clear(&neg_c0);

    mpq_clear(p21); mpq_clear(p22); mpq_clear(p10); mpq_clear(p11); mpq_clear(p00);
    mpq_clear(tmp); mpq_clear(a0); mpq_clear(a1); mpq_clear(n0);
    mpq_clear(u0); mpq_clear(v0); mpq_clear(lhs0); mpq_clear(one);
    poly_clear(&U); poly_clear(&V);
    poly_clear(&pa); poly_clear(&pb); poly_clear(&pg); poly_clear(&pn1);
    poly_clear(&num_rec); poly_clear(&den_rec);
    poly_clear(&term1); poly_clear(&term2); poly_clear(&W);

    if (!n0_ok || !all_n_ok) {
        fprintf(stderr, "FAIL [%s]: n0_ok=%d all_n_poly_zero=%d\n", b->name, n0_ok, all_n_ok);
        return 0;
    }
    b->proved = 1;
    return 1;
}

/* Part 1(b): Prove L(f) == 0 in Q(t)-module spanned by g(t)*y^{k-m}*(y')^m */

/* --------------------------------------------------------------------------
 * Part 1(a2): Verify a 4-singular-point Heun base ODE c2*u'' + c1*u' + c0*u = 0
 * against its claimed 3-term recurrence R_+(n)a_{n+1} + R_0(n)a_n + R_-(n)a_{n-1} = 0
 * for ALL n >= 0 (exact polynomial proportionality in Q[n] + n=0 boundary + non-vanishing).
 * -------------------------------------------------------------------------- */
static int check_heun(HypergeomBase *b, const mpq_t a1, const Poly *rec_p, const Poly *rec_0, const Poly *rec_m) {
    if (poly_is_zero(&b->c[2]) || poly_deg(&b->c[2]) != 3 || poly_deg(&b->c[1]) > 2 || poly_deg(&b->c[0]) > 1) {
        fprintf(stderr, "FAIL [%s]: invalid Heun ODE degrees\n", b->name);
        return 0;
    }
    if (b->c[2].len > 0 && mpq_sgn(b->c[2].c[0]) != 0) {
        fprintf(stderr, "FAIL [%s]: c[2](0) != 0\n", b->name);
        return 0;
    }

    mpq_t p21, p22, p23, p10, p11, p12, p00, p01, disc, tmp, gamma;
    mpq_init(p21); mpq_init(p22); mpq_init(p23);
    mpq_init(p10); mpq_init(p11); mpq_init(p12);
    mpq_init(p00); mpq_init(p01); mpq_init(disc); mpq_init(tmp); mpq_init(gamma);

    if (b->c[2].len > 1) mpq_set(p21, b->c[2].c[1]);
    if (b->c[2].len > 2) mpq_set(p22, b->c[2].c[2]);
    if (b->c[2].len > 3) mpq_set(p23, b->c[2].c[3]);
    if (b->c[1].len > 0) mpq_set(p10, b->c[1].c[0]);
    if (b->c[1].len > 1) mpq_set(p11, b->c[1].c[1]);
    if (b->c[1].len > 2) mpq_set(p12, b->c[1].c[2]);
    if (b->c[0].len > 0) mpq_set(p00, b->c[0].c[0]);
    if (b->c[0].len > 1) mpq_set(p01, b->c[0].c[1]);

    int ok = 1;
    if (mpq_sgn(p21) == 0 || mpq_sgn(p23) == 0) {
        fprintf(stderr, "FAIL [%s]: degenerate Heun (p21==0 or p23==0)\n", b->name);
        ok = 0;
    }
    if (ok) {
        mpq_mul(disc, p22, p22);
        mpq_mul(tmp, p21, p23);
        mpq_mul_2exp(tmp, tmp, 2);
        mpq_sub(disc, disc, tmp);
        if (mpq_sgn(disc) == 0) {
            fprintf(stderr, "FAIL [%s]: non-distinct finite singular points\n", b->name);
            ok = 0;
        }
    }
    if (ok) {
        mpq_div(gamma, p10, p21);
        if (mpz_cmp_ui(mpq_denref(gamma), 1) == 0 && mpz_sgn(mpq_numref(gamma)) <= 0) {
            fprintf(stderr, "FAIL [%s]: gamma = p10/p21 is non-positive integer\n", b->name);
            ok = 0;
        }
    }

    Poly Pp, P0, Pm, t1, t2, W1, W2, W3;
    poly_init(&Pp); poly_init(&P0); poly_init(&Pm);
    poly_init(&t1); poly_init(&t2);
    poly_init(&W1); poly_init(&W2); poly_init(&W3);

    int n0_ok = 0, all_n_ok = 0;
    if (ok) {
        /* P_+(n) = p10 + (p21 + p10)*n + p21*n^2 */
        poly_set_coeff_q(&Pp, 0, p10);
        mpq_add(tmp, p21, p10); poly_set_coeff_q(&Pp, 1, tmp);
        poly_set_coeff_q(&Pp, 2, p21);

        /* P_0(n) = p00 + (p11 - p22)*n + p22*n^2 */
        poly_set_coeff_q(&P0, 0, p00);
        mpq_sub(tmp, p11, p22); poly_set_coeff_q(&P0, 1, tmp);
        poly_set_coeff_q(&P0, 2, p22);

        /* P_-(n) = (2*p23 - p12 + p01) + (p12 - 3*p23)*n + p23*n^2 */
        mpq_t two, three, c0m, c1m;
        mpq_init(two); mpq_init(three); mpq_init(c0m); mpq_init(c1m);
        mpq_set_ui(two, 2, 1); mpq_set_ui(three, 3, 1);
        mpq_mul(c0m, two, p23); mpq_sub(c0m, c0m, p12); mpq_add(c0m, c0m, p01);
        mpq_mul(c1m, three, p23); mpq_sub(c1m, p12, c1m);
        poly_set_coeff_q(&Pm, 0, c0m);
        poly_set_coeff_q(&Pm, 1, c1m);
        poly_set_coeff_q(&Pm, 2, p23);
        mpq_clear(two); mpq_clear(three); mpq_clear(c0m); mpq_clear(c1m);

        /* n=0 boundary check */
        mpq_t lhs_ode, lhs_rec, rp0, r00;
        mpq_init(lhs_ode); mpq_init(lhs_rec); mpq_init(rp0); mpq_init(r00);
        mpq_mul(lhs_ode, p10, a1); mpq_add(lhs_ode, lhs_ode, p00);
        if (rec_p->len > 0) mpq_set(rp0, rec_p->c[0]);
        if (rec_0->len > 0) mpq_set(r00, rec_0->c[0]);
        mpq_mul(lhs_rec, rp0, a1); mpq_add(lhs_rec, lhs_rec, r00);
        if (mpq_sgn(lhs_ode) == 0 && mpq_sgn(lhs_rec) == 0) n0_ok = 1;
        mpq_clear(lhs_ode); mpq_clear(lhs_rec); mpq_clear(rp0); mpq_clear(r00);

        /* Proportionality in Q[n] */
        if (!poly_is_zero(&Pp) && !poly_is_zero(rec_p)) {
            poly_mul(&t1, &Pp, rec_0); poly_mul(&t2, &P0, rec_p); poly_sub(&W1, &t1, &t2);
            poly_mul(&t1, &Pp, rec_m); poly_mul(&t2, &Pm, rec_p); poly_sub(&W2, &t1, &t2);
            poly_mul(&t1, &P0, rec_m); poly_mul(&t2, &Pm, rec_0); poly_sub(&W3, &t1, &t2);
            if (poly_is_zero(&W1) && poly_is_zero(&W2) && poly_is_zero(&W3)) all_n_ok = 1;
        }
    }

    Poly neg_c1, neg_c0;
    poly_init(&neg_c1); poly_init(&neg_c0);
    poly_neg(&neg_c1, &b->c[1]);
    poly_neg(&neg_c0, &b->c[0]);
    rat_set_frac(&b->A, &neg_c1, &b->c[2]);
    rat_set_frac(&b->B, &neg_c0, &b->c[2]);
    poly_clear(&neg_c1); poly_clear(&neg_c0);

    mpq_clear(p21); mpq_clear(p22); mpq_clear(p23);
    mpq_clear(p10); mpq_clear(p11); mpq_clear(p12);
    mpq_clear(p00); mpq_clear(p01); mpq_clear(disc); mpq_clear(tmp); mpq_clear(gamma);
    poly_clear(&Pp); poly_clear(&P0); poly_clear(&Pm);
    poly_clear(&t1); poly_clear(&t2);
    poly_clear(&W1); poly_clear(&W2); poly_clear(&W3);

    if (!ok || !n0_ok || !all_n_ok) {
        fprintf(stderr, "FAIL [%s]: n0_ok=%d all_n_poly_zero=%d\n", b->name, n0_ok, all_n_ok);
        return 0;
    }
    b->proved = 1;
    return 1;
}

static int check_module_ode(
    const char *name,
    const HypergeomBase *base,
    int k,
    int order,
    const Rat *gauge,
    const Rat init_vec[MAX_K + 1],
    const Poly coeffs[MAX_ORDER + 1]
) {
    if (!base->proved) {
        fprintf(stderr, "FAIL [%s]: base %s not proved\n", name, base->name);
        return 0;
    }
    if (poly_is_zero(&coeffs[order])) {
        fprintf(stderr, "FAIL [%s]: leading coefficient of order %d is zero\n", name, order);
        return 0;
    }

    int dim = k + 1;
    Rat cur[MAX_K + 1], nxt[MAX_K + 1], acc[MAX_K + 1];
    for (int m = 0; m < dim; m++) {
        rat_init(&cur[m]);
        rat_init(&nxt[m]);
        rat_init(&acc[m]);
        rat_set(&cur[m], &init_vec[m]);
        rat_zero(&acc[m]);
    }

    Rat tmp, tmp2, c_rat;
    rat_init(&tmp); rat_init(&tmp2); rat_init(&c_rat);
    mpq_t mq;
    mpq_init(mq);

    for (int j = 0; j <= order; j++) {
        /* acc += coeffs[j] * cur */
        if (!poly_is_zero(&coeffs[j])) {
            rat_set_poly(&c_rat, &coeffs[j]);
            for (int m = 0; m < dim; m++) {
                if (!rat_is_zero(&cur[m])) {
                    rat_mul(&tmp, &c_rat, &cur[m]);
                    rat_add(&acc[m], &acc[m], &tmp);
                }
            }
        }
        if (j == order) break;

        /* Differentiate cur -> nxt:
         * nxt[m] = cur[m]' + (gauge + m*A)*cur[m] + (k - m + 1)*cur[m-1] + (m + 1)*B*cur[m+1] */
        for (int m = 0; m < dim; m++) {
            rat_zero(&nxt[m]);
            /* cur[m]' */
            if (!rat_is_zero(&cur[m])) {
                rat_deriv(&tmp, &cur[m]);
                rat_add(&nxt[m], &nxt[m], &tmp);

                /* (gauge + m*A)*cur[m] */
                mpq_set_si(mq, m, 1);
                rat_scale_q(&tmp, &base->A, mq);
                rat_add(&tmp, &tmp, gauge);
                rat_mul(&tmp2, &tmp, &cur[m]);
                rat_add(&nxt[m], &nxt[m], &tmp2);
            }
            /* (k - (m - 1)) * cur[m - 1] */
            if (m > 0 && !rat_is_zero(&cur[m - 1])) {
                mpq_set_si(mq, k - (m - 1), 1);
                rat_scale_q(&tmp, &cur[m - 1], mq);
                rat_add(&nxt[m], &nxt[m], &tmp);
            }
            /* (m + 1) * B * cur[m + 1] */
            if (m + 1 < dim && !rat_is_zero(&cur[m + 1])) {
                mpq_set_si(mq, m + 1, 1);
                rat_scale_q(&tmp, &base->B, mq);
                rat_mul(&tmp2, &tmp, &cur[m + 1]);
                rat_add(&nxt[m], &nxt[m], &tmp2);
            }
        }
        for (int m = 0; m < dim; m++) {
            rat_set(&cur[m], &nxt[m]);
        }
    }

    int ok = 1;
    for (int m = 0; m < dim; m++) {
        if (!rat_is_zero(&acc[m])) {
            fprintf(stderr, "FAIL [%s]: non-zero residual at basis m=%d: ", name, m);
            rat_fprint(stderr, &acc[m], "t");
            fputc('\n', stderr);
            ok = 0;
        }
    }

    mpq_clear(mq);
    rat_clear(&tmp); rat_clear(&tmp2); rat_clear(&c_rat);
    for (int m = 0; m < dim; m++) {
        rat_clear(&cur[m]);
        rat_clear(&nxt[m]);
        rat_clear(&acc[m]);
    }
    return ok;
}

static const HypergeomBase *find_base(const char *name) {
    for (int i = 0; i < g_nbases; i++) {
        if (strcmp(g_bases[i].name, name) == 0) return &g_bases[i];
    }
    return NULL;
}

static const ProvedODE *find_ode(const char *name) {
    for (int i = 0; i < g_nodes; i++) {
        if (strcmp(g_odes[i].name, name) == 0) return &g_odes[i];
    }
    return NULL;
}

static void record_ode(const char *name, int order, const Poly *coeffs) {
    if (g_nodes >= MAX_ODES) return;
    ProvedODE *o = &g_odes[g_nodes++];
    strncpy(o->name, name, sizeof(o->name) - 1);
    o->name[sizeof(o->name) - 1] = '\0';
    o->order = order;
    for (int j = 0; j <= order; j++) {
        poly_init(&o->c[j]);
        poly_set(&o->c[j], &coeffs[j]);
    }
    o->proved = 1;
}


/* ============================================================================
 * Genus-1 Elliptic Function Field K = Q(x)[Y] / (Y^2 - Q(x)) Support
 * ============================================================================ */

typedef struct {
    Rat r0;
    Rat r1;
} K2;

typedef struct {
    char name[64];
    Poly Q;
    Poly Qp;
    Rat Q_rat;
    Rat Qp_rat;
    K2 R;
    int proved;
} EllipticBase;

static EllipticBase g_ebases[MAX_BASES];
static int g_nebases = 0;

static void k2_init(K2 *a) { rat_init(&a->r0); rat_init(&a->r1); }
static void k2_clear(K2 *a) { rat_clear(&a->r0); rat_clear(&a->r1); }
static void k2_zero(K2 *a) { rat_zero(&a->r0); rat_zero(&a->r1); }
static void k2_set(K2 *dst, const K2 *src) { rat_set(&dst->r0, &src->r0); rat_set(&dst->r1, &src->r1); }
static int  k2_is_zero(const K2 *a) { return rat_is_zero(&a->r0) && rat_is_zero(&a->r1); }

static void k2_add(K2 *out, const K2 *a, const K2 *b) {
    rat_add(&out->r0, &a->r0, &b->r0);
    rat_add(&out->r1, &a->r1, &b->r1);
}

static void k2_scale_q(K2 *out, const K2 *a, const mpq_t s) {
    rat_scale_q(&out->r0, &a->r0, s);
    rat_scale_q(&out->r1, &a->r1, s);
}

static void k2_mul(K2 *out, const K2 *a, const K2 *b, const Rat *Q_rat) {
    Rat t0, t1, t2, t3, r0, r1;
    rat_init(&t0); rat_init(&t1); rat_init(&t2); rat_init(&t3);
    rat_init(&r0); rat_init(&r1);
    rat_mul(&t0, &a->r0, &b->r0);
    rat_mul(&t1, &a->r1, &b->r1);
    rat_mul(&t2, &t1, Q_rat);
    rat_add(&r0, &t0, &t2);
    rat_mul(&t0, &a->r0, &b->r1);
    rat_mul(&t3, &a->r1, &b->r0);
    rat_add(&r1, &t0, &t3);
    rat_set(&out->r0, &r0);
    rat_set(&out->r1, &r1);
    rat_clear(&t0); rat_clear(&t1); rat_clear(&t2); rat_clear(&t3);
    rat_clear(&r0); rat_clear(&r1);
}

/* delta_E(r0 + r1*Y) = (r1' * Q + (1/2) * r1 * Q') + r0' * Y */
static void k2_delta(K2 *out, const K2 *a, const Rat *Q_rat, const Rat *Qp_rat) {
    Rat dr0, dr1, t0, t1, t2, half_t;
    rat_init(&dr0); rat_init(&dr1); rat_init(&t0); rat_init(&t1); rat_init(&t2); rat_init(&half_t);
    rat_deriv(&dr0, &a->r0);
    rat_deriv(&dr1, &a->r1);
    rat_mul(&t0, &dr1, Q_rat);
    rat_mul(&t1, &a->r1, Qp_rat);
    mpq_t half; mpq_init(half); mpq_set_si(half, 1, 2);
    rat_scale_q(&half_t, &t1, half);
    rat_add(&t2, &t0, &half_t);
    rat_set(&out->r0, &t2);
    rat_set(&out->r1, &dr0);
    mpq_clear(half);
    rat_clear(&dr0); rat_clear(&dr1); rat_clear(&t0); rat_clear(&t1); rat_clear(&t2); rat_clear(&half_t);
}

static const EllipticBase *find_ebase(const char *name) {
    for (int i = 0; i < g_nebases; i++) {
        if (strcmp(g_ebases[i].name, name) == 0) return &g_ebases[i];
    }
    return NULL;
}

static int read_k2(FILE *fp, K2 *out) {
    Poly n0, d0, n1, d1;
    poly_init(&n0); poly_init(&d0); poly_init(&n1); poly_init(&d1);
    int ok = read_poly(fp, &n0) && read_poly(fp, &d0) && read_poly(fp, &n1) && read_poly(fp, &d1);
    if (ok && (poly_is_zero(&d0) || poly_is_zero(&d1))) {
        fprintf(stderr, "PARSE ERROR: zero denominator in K2 element\n");
        ok = 0;
    }
    if (ok) {
        rat_set_frac(&out->r0, &n0, &d0);
        rat_set_frac(&out->r1, &n1, &d1);
    }
    poly_clear(&n0); poly_clear(&d0); poly_clear(&n1); poly_clear(&d1);
    return ok;
}

/* Verify smooth genus-1 curve Y^2 = Q(x) (deg Q = 3, nonzero cubic discriminant) */
static int check_elliptic_base(EllipticBase *eb) {
    if (poly_deg(&eb->Q) != 3) {
        fprintf(stderr, "FAIL [%s]: deg(Q) = %ld, expected 3\n", eb->name, poly_deg(&eb->Q));
        return 0;
    }
    /* Q(x) = d + c*x + b*x^2 + a*x^3; disc = b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d */
    mpq_t a, b, c, d, disc, t1, t2;
    mpq_init(a); mpq_init(b); mpq_init(c); mpq_init(d);
    mpq_init(disc); mpq_init(t1); mpq_init(t2);
    mpq_set(d, eb->Q.c[0]);
    mpq_set(c, eb->Q.c[1]);
    mpq_set(b, eb->Q.c[2]);
    mpq_set(a, eb->Q.c[3]);

    /* t1 = b^2 * c^2 */
    mpq_mul(t1, b, b); mpq_mul(t2, c, c); mpq_mul(disc, t1, t2);
    /* - 4*a*c^3 */
    mpq_mul(t1, t2, c); mpq_mul(t1, t1, a); mpq_set_si(t2, 4, 1); mpq_mul(t1, t1, t2); mpq_sub(disc, disc, t1);
    /* - 4*b^3*d */
    mpq_mul(t1, b, b); mpq_mul(t1, t1, b); mpq_mul(t1, t1, d); mpq_set_si(t2, 4, 1); mpq_mul(t1, t1, t2); mpq_sub(disc, disc, t1);
    /* - 27*a^2*d^2 */
    mpq_mul(t1, a, a); mpq_mul(t2, d, d); mpq_mul(t1, t1, t2); mpq_set_si(t2, 27, 1); mpq_mul(t1, t1, t2); mpq_sub(disc, disc, t1);
    /* + 18*a*b*c*d */
    mpq_mul(t1, a, b); mpq_mul(t1, t1, c); mpq_mul(t1, t1, d); mpq_set_si(t2, 18, 1); mpq_mul(t1, t1, t2); mpq_add(disc, disc, t1);

    int ok = (mpq_sgn(disc) != 0);
    if (!ok) {
        fprintf(stderr, "FAIL [%s]: singular curve (cubic discriminant == 0)\n", eb->name);
    }
    mpq_clear(a); mpq_clear(b); mpq_clear(c); mpq_clear(d);
    mpq_clear(disc); mpq_clear(t1); mpq_clear(t2);
    if (!ok) return 0;

    poly_deriv(&eb->Qp, &eb->Q);
    rat_set_poly(&eb->Q_rat, &eb->Q);
    rat_set_poly(&eb->Qp_rat, &eb->Qp);
    eb->proved = 1;
    return 1;
}

/* Verify smooth genus-2 hyperelliptic curve Y^2 = H(x) (deg H in {5, 6}, gcd(H, H') == 1).
 * Squarefreeness with deg H >= 5 proves both smoothness and that H(x) is not a square in Q(x),
 * so K = Q(x)[Y]/(Y^2 - H(x)) is a field. */
static int check_hyperelliptic_base(EllipticBase *eb) {
    long d = poly_deg(&eb->Q);
    if (d < 5 || d > 6) {
        fprintf(stderr, "FAIL [%s]: deg(H) = %ld, expected 5 or 6\n", eb->name, d);
        return 0;
    }
    poly_deriv(&eb->Qp, &eb->Q);
    Poly g;
    poly_init(&g);
    poly_gcd(&g, &eb->Q, &eb->Qp);
    int ok = (poly_deg(&g) == 0);
    if (!ok) {
        fprintf(stderr, "FAIL [%s]: singular or non-squarefree curve (deg(gcd(H, H')) = %ld != 0)\n",
                eb->name, poly_deg(&g));
    }
    poly_clear(&g);
    if (!ok) return 0;

    rat_set_poly(&eb->Q_rat, &eb->Q);
    rat_set_poly(&eb->Qp_rat, &eb->Qp);
    eb->proved = 1;
    return 1;
}

/* Verify sum_{j=0}^{order} c_j * delta_E^j(v_init) == 0 identically in Sym^k(K u + K delta_E u)
 * under delta_E^2(u) = (1/2) * R * u. Proves the ODE for all n >= 0 identically over K! */
static int check_elliptic_ode(
    const char *name,
    const EllipticBase *eb,
    int k,
    int order,
    const K2 init_vec[MAX_K + 1],
    const K2 coeffs[MAX_ORDER + 1]
) {
    if (!eb->proved) {
        fprintf(stderr, "FAIL [%s]: elliptic base %s not proved\n", name, eb->name);
        return 0;
    }
    if (k2_is_zero(&coeffs[order])) {
        fprintf(stderr, "FAIL [%s]: leading K-coefficient of order %d is zero\n", name, order);
        return 0;
    }
    int dim = k + 1;
    K2 cur[MAX_K + 1], nxt[MAX_K + 1], acc[MAX_K + 1];
    for (int m = 0; m < dim; m++) {
        k2_init(&cur[m]); k2_init(&nxt[m]); k2_init(&acc[m]);
        k2_set(&cur[m], &init_vec[m]);
        k2_zero(&acc[m]);
    }
    K2 tmp, tmp2, half_R;
    k2_init(&tmp); k2_init(&tmp2); k2_init(&half_R);
    mpq_t mq; mpq_init(mq);
    mpq_set_si(mq, 1, 2);
    k2_scale_q(&half_R, &eb->R, mq);

    for (int j = 0; j <= order; j++) {
        if (!k2_is_zero(&coeffs[j])) {
            for (int m = 0; m < dim; m++) {
                if (!k2_is_zero(&cur[m])) {
                    k2_mul(&tmp, &coeffs[j], &cur[m], &eb->Q_rat);
                    k2_add(&acc[m], &acc[m], &tmp);
                }
            }
        }
        if (j == order) break;
        for (int m = 0; m < dim; m++) k2_zero(&nxt[m]);
        for (int m = 0; m < dim; m++) {
            if (k2_is_zero(&cur[m])) continue;
            /* delta_E(cur[m]) * e_m */
            k2_delta(&tmp, &cur[m], &eb->Q_rat, &eb->Qp_rat);
            k2_add(&nxt[m], &nxt[m], &tmp);
            /* (k - m) * cur[m] * e_{m+1} */
            if (m + 1 < dim) {
                mpq_set_si(mq, k - m, 1);
                k2_scale_q(&tmp, &cur[m], mq);
                k2_add(&nxt[m + 1], &nxt[m + 1], &tmp);
            }
            /* m * (1/2 * R) * cur[m] * e_{m-1} */
            if (m > 0) {
                k2_mul(&tmp, &cur[m], &half_R, &eb->Q_rat);
                mpq_set_si(mq, m, 1);
                k2_scale_q(&tmp2, &tmp, mq);
                k2_add(&nxt[m - 1], &nxt[m - 1], &tmp2);
            }
        }
        for (int m = 0; m < dim; m++) k2_set(&cur[m], &nxt[m]);
    }

    int ok = 1;
    for (int m = 0; m < dim; m++) {
        if (!k2_is_zero(&acc[m])) {
            fprintf(stderr, "FAIL [%s]: Sym^%d K-component m=%d is NONZERO\n", name, k, m);
            ok = 0;
        }
    }

    mpq_clear(mq);
    k2_clear(&tmp); k2_clear(&tmp2); k2_clear(&half_R);
    for (int m = 0; m < dim; m++) { k2_clear(&cur[m]); k2_clear(&nxt[m]); k2_clear(&acc[m]); }
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <modular_odes.txt>\n", argv[0]);
        return 2;
    }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open '%s'\n", argv[1]);
        return 2;
    }

    char tok[TOK_BUF];
    int total = 0, passed = 0, failed = 0;

    for (;;) {
        int r = next_tok(fp, tok, sizeof(tok));
        if (r < 0) { fclose(fp); return 2; }
        if (r == 0) break;

        if (strcmp(tok, "HYPERGEOM") == 0) {
            if (g_nbases >= MAX_BASES) { fprintf(stderr, "Too many bases\n"); fclose(fp); return 2; }
            HypergeomBase *b = &g_bases[g_nbases++];
            memset(b, 0, sizeof(*b));
            mpq_init(b->alpha); mpq_init(b->beta); mpq_init(b->gamma);
            for (int j = 0; j < 3; j++) poly_init(&b->c[j]);
            rat_init(&b->A); rat_init(&b->B);

            char s_alpha[256], s_beta[256], s_gamma[256], s_ord[64];
            long ord = -1;
            if (!expect_tok(fp, b->name, sizeof(b->name)) ||
                !expect_tok(fp, s_alpha, sizeof(s_alpha)) ||
                !expect_tok(fp, s_beta, sizeof(s_beta)) ||
                !expect_tok(fp, s_gamma, sizeof(s_gamma)) ||
                !expect_tok(fp, s_ord, sizeof(s_ord)) ||
                !mpq_parse_exact(b->alpha, s_alpha) ||
                !mpq_parse_exact(b->beta, s_beta) ||
                !mpq_parse_exact(b->gamma, s_gamma) ||
                !parse_int(s_ord, &ord) || ord != 2) {
                fprintf(stderr, "PARSE ERROR in HYPERGEOM header\n");
                fclose(fp); return 2;
            }
            int seen[3] = {0, 0, 0};
            for (;;) {
                if (!expect_tok(fp, tok, sizeof(tok))) { fclose(fp); return 2; }
                if (strcmp(tok, "END") == 0) break;
                if (strcmp(tok, "COEFF") == 0) {
                    char sj[64];
                    long j = -1;
                    if (!expect_tok(fp, sj, sizeof(sj)) || !parse_int(sj, &j) || j < 0 || j > 2) {
                        fprintf(stderr, "PARSE ERROR: bad COEFF index in HYPERGEOM\n");
                        fclose(fp); return 2;
                    }
                    if (!read_poly(fp, &b->c[j])) { fclose(fp); return 2; }
                    seen[j] = 1;
                } else {
                    fprintf(stderr, "PARSE ERROR: unexpected '%s' in HYPERGEOM\n", tok);
                    fclose(fp); return 2;
                }
            }
            if (!seen[0] || !seen[1] || !seen[2]) {
                fprintf(stderr, "PARSE ERROR: missing COEFF in HYPERGEOM %s\n", b->name);
                fclose(fp); return 2;
            }
            total++;
            if (check_hypergeom(b)) {
                passed++;
                record_ode(b->name, 2, b->c);
                printf("PROVED  HYPERGEOM  %-18s order=2  (all n >= 0 polynomial identity + n=0 boundary)\n", b->name);
            } else {
                failed++;
                printf("FAILED  HYPERGEOM  %-18s order=2\n", b->name);
            }
        } else if (strcmp(tok, "HEUN") == 0) {
            if (g_nbases >= MAX_BASES) { fprintf(stderr, "Too many bases\n"); fclose(fp); return 2; }
            HypergeomBase *b = &g_bases[g_nbases++];
            memset(b, 0, sizeof(*b));
            mpq_init(b->alpha); mpq_init(b->beta); mpq_init(b->gamma);
            for (int j = 0; j < 3; j++) poly_init(&b->c[j]);
            rat_init(&b->A); rat_init(&b->B);

            mpq_t a1; mpq_init(a1);
            Poly rec_p, rec_0, rec_m;
            poly_init(&rec_p); poly_init(&rec_0); poly_init(&rec_m);
            char s_a1[256], s_ord[64];
            long ord = -1;
            if (!expect_tok(fp, b->name, sizeof(b->name)) ||
                !expect_tok(fp, s_a1, sizeof(s_a1)) ||
                !expect_tok(fp, s_ord, sizeof(s_ord)) ||
                !mpq_parse_exact(a1, s_a1) ||
                !parse_int(s_ord, &ord) || ord != 2) {
                fprintf(stderr, "PARSE ERROR in HEUN header\n");
                fclose(fp); return 2;
            }
            int seen[3] = {0, 0, 0};
            int seen_rp = 0, seen_r0 = 0, seen_rm = 0;
            for (;;) {
                if (!expect_tok(fp, tok, sizeof(tok))) { fclose(fp); return 2; }
                if (strcmp(tok, "END") == 0) break;
                if (strcmp(tok, "REC_P") == 0) {
                    if (!read_poly(fp, &rec_p)) { fclose(fp); return 2; }
                    seen_rp = 1;
                } else if (strcmp(tok, "REC_0") == 0) {
                    if (!read_poly(fp, &rec_0)) { fclose(fp); return 2; }
                    seen_r0 = 1;
                } else if (strcmp(tok, "REC_M") == 0) {
                    if (!read_poly(fp, &rec_m)) { fclose(fp); return 2; }
                    seen_rm = 1;
                } else if (strcmp(tok, "COEFF") == 0) {
                    char sj[64];
                    long j = -1;
                    if (!expect_tok(fp, sj, sizeof(sj)) || !parse_int(sj, &j) || j < 0 || j > 2) {
                        fprintf(stderr, "PARSE ERROR: bad COEFF index in HEUN\n");
                        fclose(fp); return 2;
                    }
                    if (!read_poly(fp, &b->c[j])) { fclose(fp); return 2; }
                    seen[j] = 1;
                } else {
                    fprintf(stderr, "PARSE ERROR: unexpected '%s' in HEUN\n", tok);
                    fclose(fp); return 2;
                }
            }
            if (!seen[0] || !seen[1] || !seen[2] || !seen_rp || !seen_r0 || !seen_rm) {
                fprintf(stderr, "PARSE ERROR: missing fields in HEUN %s\n", b->name);
                fclose(fp); return 2;
            }
            total++;
            if (check_heun(b, a1, &rec_p, &rec_0, &rec_m)) {
                passed++;
                record_ode(b->name, 2, b->c);
                printf("PROVED  HEUN       %-18s order=2  (all n >= 0 3-term recurrence + n=0 boundary)\n", b->name);
            } else {
                failed++;
                printf("FAILED  HEUN       %-18s order=2\n", b->name);
            }
            mpq_clear(a1);
            poly_clear(&rec_p); poly_clear(&rec_0); poly_clear(&rec_m);
        } else if (strcmp(tok, "MODULE_ODE") == 0) {
            char name[64], base_name[64], sk[64], sord[64];
            long k = -1, ord = -1;
            if (!expect_tok(fp, name, sizeof(name)) ||
                !expect_tok(fp, base_name, sizeof(base_name)) ||
                !expect_tok(fp, sk, sizeof(sk)) ||
                !expect_tok(fp, sord, sizeof(sord)) ||
                !parse_int(sk, &k) || k < 1 || k > MAX_K ||
                !parse_int(sord, &ord) || ord < 1 || ord > MAX_ORDER) {
                fprintf(stderr, "PARSE ERROR in MODULE_ODE header\n");
                fclose(fp); return 2;
            }
            const HypergeomBase *base = find_base(base_name);
            if (!base) {
                fprintf(stderr, "PARSE ERROR: unknown base '%s' for %s\n", base_name, name);
                fclose(fp); return 2;
            }
            Rat gauge;
            rat_init(&gauge);
            rat_zero(&gauge);
            Rat init_vec[MAX_K + 1];
            for (int m = 0; m <= k; m++) { rat_init(&init_vec[m]); rat_zero(&init_vec[m]); }
            Poly coeffs[MAX_ORDER + 1];
            int seen[MAX_ORDER + 1];
            for (int j = 0; j <= ord; j++) { poly_init(&coeffs[j]); seen[j] = 0; }
            int has_gauge = 0, has_init = 0;

            for (;;) {
                if (!expect_tok(fp, tok, sizeof(tok))) { fclose(fp); return 2; }
                if (strcmp(tok, "END") == 0) break;
                if (strcmp(tok, "GAUGE") == 0) {
                    if (!read_rat(fp, &gauge)) { fclose(fp); return 2; }
                    has_gauge = 1;
                } else if (strcmp(tok, "INIT_VEC") == 0) {
                    char sm[64]; long m = -1;
                    if (!expect_tok(fp, sm, sizeof(sm)) || !parse_int(sm, &m) || m < 0 || m > k) {
                        fprintf(stderr, "PARSE ERROR: bad INIT_VEC index\n");
                        fclose(fp); return 2;
                    }
                    if (!read_rat(fp, &init_vec[m])) { fclose(fp); return 2; }
                    has_init = 1;
                } else if (strcmp(tok, "COEFF") == 0) {
                    char sj[64]; long j = -1;
                    if (!expect_tok(fp, sj, sizeof(sj)) || !parse_int(sj, &j) || j < 0 || j > ord) {
                        fprintf(stderr, "PARSE ERROR: bad COEFF index in MODULE_ODE\n");
                        fclose(fp); return 2;
                    }
                    if (!read_poly(fp, &coeffs[j])) { fclose(fp); return 2; }
                    seen[j] = 1;
                } else {
                    fprintf(stderr, "PARSE ERROR: unexpected '%s' in MODULE_ODE\n", tok);
                    fclose(fp); return 2;
                }
            }
            if (!has_gauge || !has_init) {
                fprintf(stderr, "PARSE ERROR: missing GAUGE or INIT_VEC in %s\n", name);
                fclose(fp); return 2;
            }
            for (int j = 0; j <= ord; j++) {
                if (!seen[j]) {
                    fprintf(stderr, "PARSE ERROR: missing COEFF %d in %s\n", j, name);
                    fclose(fp); return 2;
                }
            }

            total++;
            if (check_module_ode(name, base, (int)k, (int)ord, &gauge, init_vec, coeffs)) {
                passed++;
                record_ode(name, (int)ord, coeffs);
                printf("PROVED  MODULE_ODE %-18s order=%-2ld k=%-2ld base=%s\n", name, ord, k, base->name);
            } else {
                failed++;
                printf("FAILED  MODULE_ODE %-18s order=%-2ld k=%-2ld base=%s\n", name, ord, k, base->name);
            }

            rat_clear(&gauge);
            for (int m = 0; m <= k; m++) rat_clear(&init_vec[m]);
            for (int j = 0; j <= ord; j++) poly_clear(&coeffs[j]);
        } else if (strcmp(tok, "SIGMA1_FROM_E2") == 0) {
            char name[64], e2_name[64], s_c1[128], s_c2[128], sord[64];
            mpq_t c_const, c_e2;
            mpq_init(c_const); mpq_init(c_e2);
            long ord = -1;
            if (!expect_tok(fp, name, sizeof(name)) ||
                !expect_tok(fp, e2_name, sizeof(e2_name)) ||
                !expect_tok(fp, s_c1, sizeof(s_c1)) ||
                !expect_tok(fp, s_c2, sizeof(s_c2)) ||
                !expect_tok(fp, sord, sizeof(sord)) ||
                !mpq_parse_exact(c_const, s_c1) ||
                !mpq_parse_exact(c_e2, s_c2) ||
                !parse_int(sord, &ord) || ord < 1 || ord > MAX_ORDER) {
                fprintf(stderr, "PARSE ERROR in SIGMA1_FROM_E2 header\n");
                fclose(fp); return 2;
            }
            const ProvedODE *e2 = find_ode(e2_name);
            if (!e2 || !e2->proved || ord != e2->order + 1) {
                fprintf(stderr, "PARSE ERROR: invalid base ODE '%s' for %s\n", e2_name, name);
                fclose(fp); return 2;
            }
            Poly inhom_rhs;
            poly_init(&inhom_rhs);
            Poly hom[MAX_ORDER + 1];
            int seen[MAX_ORDER + 1];
            for (int j = 0; j <= ord; j++) { poly_init(&hom[j]); seen[j] = 0; }
            int has_rhs = 0;

            for (;;) {
                if (!expect_tok(fp, tok, sizeof(tok))) { fclose(fp); return 2; }
                if (strcmp(tok, "END") == 0) break;
                if (strcmp(tok, "INHOM_RHS") == 0) {
                    if (!read_poly(fp, &inhom_rhs)) { fclose(fp); return 2; }
                    has_rhs = 1;
                } else if (strcmp(tok, "HOM_COEFF") == 0) {
                    char sj[64]; long j = -1;
                    if (!expect_tok(fp, sj, sizeof(sj)) || !parse_int(sj, &j) || j < 0 || j > ord) {
                        fprintf(stderr, "PARSE ERROR: bad HOM_COEFF index\n");
                        fclose(fp); return 2;
                    }
                    if (!read_poly(fp, &hom[j])) { fclose(fp); return 2; }
                    seen[j] = 1;
                } else {
                    fprintf(stderr, "PARSE ERROR: unexpected '%s' in SIGMA1_FROM_E2\n", tok);
                    fclose(fp); return 2;
                }
            }
            if (!has_rhs) { fprintf(stderr, "PARSE ERROR: missing INHOM_RHS\n"); fclose(fp); return 2; }
            for (int j = 0; j <= ord; j++) {
                if (!seen[j]) { fprintf(stderr, "PARSE ERROR: missing HOM_COEFF %d\n", j); fclose(fp); return 2; }
            }

            /* 1) Check inhomogeneous: L_E2(c_const + c_e2 * E2) = c_const * c_0(t) == inhom_rhs */
            Poly expected_rhs;
            poly_init(&expected_rhs);
            poly_scale_q(&expected_rhs, &e2->c[0], c_const);
            int inhom_ok = poly_equal(&expected_rhs, &inhom_rhs);
            /* Also require inhom_rhs to be a constant so D(inhom_rhs) == 0 */
            int const_rhs_ok = (poly_deg(&expected_rhs) <= 0);

            /* 2) Compute D * L_E2: coeff of D^j is c_{j-1} + c_j' */
            Poly dl[MAX_ORDER + 1], dp;
            poly_init(&dp);
            for (int j = 0; j <= ord; j++) {
                poly_init(&dl[j]);
                poly_zero(&dl[j]);
            }
            for (int j = 0; j <= e2->order; j++) {
                poly_deriv(&dp, &e2->c[j]);
                poly_add(&dl[j], &dl[j], &dp);
                poly_add(&dl[j + 1], &dl[j + 1], &e2->c[j]);
            }
            /* Check hom == scalar * dl with nonzero rational scalar */
            int hom_ok = !poly_is_zero(&hom[ord]) && !poly_is_zero(&dl[ord]);
            if (hom_ok) {
                mpq_t ratio;
                mpq_init(ratio);
                mpq_div(ratio, hom[ord].c[hom[ord].len - 1], dl[ord].c[dl[ord].len - 1]);
                if (mpq_sgn(ratio) == 0) {
                    hom_ok = 0;
                } else {
                    Poly scaled;
                    poly_init(&scaled);
                    for (int j = 0; j <= ord; j++) {
                        poly_scale_q(&scaled, &dl[j], ratio);
                        if (!poly_equal(&scaled, &hom[j])) {
                            hom_ok = 0;
                            break;
                        }
                    }
                    poly_clear(&scaled);
                }
                mpq_clear(ratio);
            }

            total++;
            if (inhom_ok && const_rhs_ok && hom_ok) {
                passed++;
                record_ode(name, (int)ord, hom);
                printf("PROVED  SIGMA1     %-18s inhom_order=%d (RHS=", name, e2->order);
                poly_fprint(stdout, &expected_rhs, "t");
                printf(") hom_order=%ld\n", ord);
            } else {
                failed++;
                fprintf(stderr, "FAIL [%s]: inhom_ok=%d const_rhs_ok=%d hom_ok=%d\n",
                        name, inhom_ok, const_rhs_ok, hom_ok);
                printf("FAILED  SIGMA1     %-18s\n", name);
            }

            mpq_clear(c_const); mpq_clear(c_e2);
            poly_clear(&inhom_rhs); poly_clear(&expected_rhs); poly_clear(&dp);
            for (int j = 0; j <= ord; j++) { poly_clear(&hom[j]); poly_clear(&dl[j]); }
        } else if (strcmp(tok, "ELLIPTIC_BASE") == 0) {
            if (g_nebases >= MAX_BASES) { fprintf(stderr, "Too many elliptic bases\n"); fclose(fp); return 2; }
            EllipticBase *eb = &g_ebases[g_nebases++];
            memset(eb, 0, sizeof(*eb));
            poly_init(&eb->Q); poly_init(&eb->Qp);
            rat_init(&eb->Q_rat); rat_init(&eb->Qp_rat);
            k2_init(&eb->R);
            if (!expect_tok(fp, eb->name, sizeof(eb->name))) { fclose(fp); return 2; }
            int seen_q = 0, seen_r = 0;
            for (;;) {
                if (!expect_tok(fp, tok, sizeof(tok))) { fclose(fp); return 2; }
                if (strcmp(tok, "END") == 0) break;
                if (strcmp(tok, "CURVE_Q") == 0) {
                    if (!read_poly(fp, &eb->Q)) { fclose(fp); return 2; }
                    seen_q = 1;
                } else if (strcmp(tok, "POTENTIAL_R") == 0) {
                    if (!read_k2(fp, &eb->R)) { fclose(fp); return 2; }
                    seen_r = 1;
                } else {
                    fprintf(stderr, "PARSE ERROR: unexpected '%s' in ELLIPTIC_BASE\n", tok);
                    fclose(fp); return 2;
                }
            }
            if (!seen_q || !seen_r) {
                fprintf(stderr, "PARSE ERROR: missing CURVE_Q or POTENTIAL_R in ELLIPTIC_BASE %s\n", eb->name);
                fclose(fp); return 2;
            }
            total++;
            if (check_elliptic_base(eb)) {
                passed++;
                printf("PROVED  ELLIPTIC_BASE %-15s deg(Q)=3  (smooth genus-1 curve, K=Q(x)[Y]/(Y^2-Q) field)\n", eb->name);
            } else {
                failed++;
                printf("FAILED  ELLIPTIC_BASE %-15s\n", eb->name);
            }
        } else if (strcmp(tok, "ELLIPTIC_ODE") == 0) {
            char name[64], base_name[64], sk[64], sord[64];
            long k = -1, ord = -1;
            if (!expect_tok(fp, name, sizeof(name)) ||
                !expect_tok(fp, base_name, sizeof(base_name)) ||
                !expect_tok(fp, sk, sizeof(sk)) ||
                !expect_tok(fp, sord, sizeof(sord)) ||
                !parse_int(sk, &k) || k < 1 || k > MAX_K ||
                !parse_int(sord, &ord) || ord < 1 || ord > MAX_ORDER) {
                fprintf(stderr, "PARSE ERROR in ELLIPTIC_ODE header\n");
                fclose(fp); return 2;
            }
            const EllipticBase *eb = find_ebase(base_name);
            if (!eb) {
                fprintf(stderr, "PARSE ERROR: unknown elliptic base '%s' for %s\n", base_name, name);
                fclose(fp); return 2;
            }
            K2 init_vec[MAX_K + 1], coeffs[MAX_ORDER + 1];
            int seen_c[MAX_ORDER + 1];
            for (int m = 0; m <= k; m++) { k2_init(&init_vec[m]); k2_zero(&init_vec[m]); }
            for (int j = 0; j <= ord; j++) { k2_init(&coeffs[j]); k2_zero(&coeffs[j]); seen_c[j] = 0; }
            for (;;) {
                if (!expect_tok(fp, tok, sizeof(tok))) { fclose(fp); return 2; }
                if (strcmp(tok, "END") == 0) break;
                if (strcmp(tok, "INIT") == 0) {
                    char sm[64]; long m = -1;
                    if (!expect_tok(fp, sm, sizeof(sm)) || !parse_int(sm, &m) || m < 0 || m > k) {
                        fprintf(stderr, "PARSE ERROR: bad INIT index in ELLIPTIC_ODE\n");
                        fclose(fp); return 2;
                    }
                    if (!read_k2(fp, &init_vec[m])) { fclose(fp); return 2; }
                } else if (strcmp(tok, "KCOEFF") == 0) {
                    char sj[64]; long j = -1;
                    if (!expect_tok(fp, sj, sizeof(sj)) || !parse_int(sj, &j) || j < 0 || j > ord) {
                        fprintf(stderr, "PARSE ERROR: bad KCOEFF index in ELLIPTIC_ODE\n");
                        fclose(fp); return 2;
                    }
                    if (!read_k2(fp, &coeffs[j])) { fclose(fp); return 2; }
                    seen_c[j] = 1;
                } else {
                    fprintf(stderr, "PARSE ERROR: unexpected '%s' in ELLIPTIC_ODE\n", tok);
                    fclose(fp); return 2;
                }
            }
            for (int j = 0; j <= ord; j++) {
                if (!seen_c[j]) {
                    fprintf(stderr, "PARSE ERROR: missing KCOEFF %d in ELLIPTIC_ODE %s\n", j, name);
                    fclose(fp); return 2;
                }
            }
            total++;
            if (check_elliptic_ode(name, eb, (int)k, (int)ord, init_vec, coeffs)) {
                passed++;
                printf("PROVED  ELLIPTIC_ODE  %-15s order=%ld  k=%ld  base=%s  (all n >= 0 in K<delta_E>)\n",
                       name, ord, k, base_name);
            } else {
                failed++;
                printf("FAILED  ELLIPTIC_ODE  %-15s order=%ld  k=%ld  base=%s\n",
                       name, ord, k, base_name);
            }
            for (int m = 0; m <= k; m++) k2_clear(&init_vec[m]);
            for (int j = 0; j <= ord; j++) k2_clear(&coeffs[j]);
        } else if (strcmp(tok, "HYPERELLIPTIC_BASE") == 0) {
            if (g_nebases >= MAX_BASES) { fprintf(stderr, "Too many elliptic/hyperelliptic bases\n"); fclose(fp); return 2; }
            EllipticBase *eb = &g_ebases[g_nebases++];
            memset(eb, 0, sizeof(*eb));
            poly_init(&eb->Q); poly_init(&eb->Qp);
            rat_init(&eb->Q_rat); rat_init(&eb->Qp_rat);
            k2_init(&eb->R);
            if (!expect_tok(fp, eb->name, sizeof(eb->name))) { fclose(fp); return 2; }
            int seen_h = 0, seen_r = 0;
            for (;;) {
                if (!expect_tok(fp, tok, sizeof(tok))) { fclose(fp); return 2; }
                if (strcmp(tok, "END") == 0) break;
                if (strcmp(tok, "CURVE_H") == 0 || strcmp(tok, "CURVE_Q") == 0) {
                    if (!read_poly(fp, &eb->Q)) { fclose(fp); return 2; }
                    seen_h = 1;
                } else if (strcmp(tok, "POTENTIAL_R") == 0) {
                    if (!read_k2(fp, &eb->R)) { fclose(fp); return 2; }
                    seen_r = 1;
                } else {
                    fprintf(stderr, "PARSE ERROR: unexpected '%s' in HYPERELLIPTIC_BASE\n", tok);
                    fclose(fp); return 2;
                }
            }
            if (!seen_h || !seen_r) {
                fprintf(stderr, "PARSE ERROR: missing CURVE_H or POTENTIAL_R in HYPERELLIPTIC_BASE %s\n", eb->name);
                fclose(fp); return 2;
            }
            total++;
            if (check_hyperelliptic_base(eb)) {
                passed++;
                printf("PROVED  HYPERELLIPTIC_BASE %-15s deg(H)=%ld  (smooth genus-2 curve, gcd(H,H')=1, K=Q(x)[Y]/(Y^2-H) field)\n",
                       eb->name, poly_deg(&eb->Q));
            } else {
                failed++;
                printf("FAILED  HYPERELLIPTIC_BASE %-15s\n", eb->name);
            }
        } else if (strcmp(tok, "HYPERELLIPTIC_ODE") == 0) {
            char name[64], base_name[64], sk[64], sord[64];
            long k = -1, ord = -1;
            if (!expect_tok(fp, name, sizeof(name)) ||
                !expect_tok(fp, base_name, sizeof(base_name)) ||
                !expect_tok(fp, sk, sizeof(sk)) ||
                !expect_tok(fp, sord, sizeof(sord)) ||
                !parse_int(sk, &k) || k < 1 || k > MAX_K ||
                !parse_int(sord, &ord) || ord < 1 || ord > MAX_ORDER) {
                fprintf(stderr, "PARSE ERROR in HYPERELLIPTIC_ODE header\n");
                fclose(fp); return 2;
            }
            const EllipticBase *eb = find_ebase(base_name);
            if (!eb) {
                fprintf(stderr, "PARSE ERROR: unknown hyperelliptic base '%s' for %s\n", base_name, name);
                fclose(fp); return 2;
            }
            K2 init_vec[MAX_K + 1], coeffs[MAX_ORDER + 1];
            int seen_c[MAX_ORDER + 1];
            for (int m = 0; m <= k; m++) { k2_init(&init_vec[m]); k2_zero(&init_vec[m]); }
            for (int j = 0; j <= ord; j++) { k2_init(&coeffs[j]); k2_zero(&coeffs[j]); seen_c[j] = 0; }
            for (;;) {
                if (!expect_tok(fp, tok, sizeof(tok))) { fclose(fp); return 2; }
                if (strcmp(tok, "END") == 0) break;
                if (strcmp(tok, "INIT") == 0) {
                    char sm[64]; long m = -1;
                    if (!expect_tok(fp, sm, sizeof(sm)) || !parse_int(sm, &m) || m < 0 || m > k) {
                        fprintf(stderr, "PARSE ERROR: bad INIT index in HYPERELLIPTIC_ODE\n");
                        fclose(fp); return 2;
                    }
                    if (!read_k2(fp, &init_vec[m])) { fclose(fp); return 2; }
                } else if (strcmp(tok, "KCOEFF") == 0) {
                    char sj[64]; long j = -1;
                    if (!expect_tok(fp, sj, sizeof(sj)) || !parse_int(sj, &j) || j < 0 || j > ord) {
                        fprintf(stderr, "PARSE ERROR: bad KCOEFF index in HYPERELLIPTIC_ODE\n");
                        fclose(fp); return 2;
                    }
                    if (!read_k2(fp, &coeffs[j])) { fclose(fp); return 2; }
                    seen_c[j] = 1;
                } else {
                    fprintf(stderr, "PARSE ERROR: unexpected '%s' in HYPERELLIPTIC_ODE\n", tok);
                    fclose(fp); return 2;
                }
            }
            for (int j = 0; j <= ord; j++) {
                if (!seen_c[j]) {
                    fprintf(stderr, "PARSE ERROR: missing KCOEFF %d in HYPERELLIPTIC_ODE %s\n", j, name);
                    fclose(fp); return 2;
                }
            }
            total++;
            if (check_elliptic_ode(name, eb, (int)k, (int)ord, init_vec, coeffs)) {
                passed++;
                printf("PROVED  HYPERELLIPTIC_ODE  %-15s order=%ld  k=%ld  base=%s  (all n >= 0 in K<delta>)\n",
                       name, ord, k, base_name);
            } else {
                failed++;
                printf("FAILED  HYPERELLIPTIC_ODE  %-15s order=%ld  k=%ld  base=%s\n",
                       name, ord, k, base_name);
            }
            for (int m = 0; m <= k; m++) k2_clear(&init_vec[m]);
            for (int j = 0; j <= ord; j++) k2_clear(&coeffs[j]);
        } else {
            fprintf(stderr, "PARSE ERROR: unknown directive '%s'\n", tok);
            fclose(fp);
            return 2;
        }
    }

    fclose(fp);

    /* Cleanup */
    for (int i = 0; i < g_nbases; i++) {
        mpq_clear(g_bases[i].alpha);
        mpq_clear(g_bases[i].beta);
        mpq_clear(g_bases[i].gamma);
        for (int j = 0; j < 3; j++) poly_clear(&g_bases[i].c[j]);
        rat_clear(&g_bases[i].A);
        rat_clear(&g_bases[i].B);
    }
    for (int i = 0; i < g_nodes; i++) {
        for (int j = 0; j <= g_odes[i].order; j++) poly_clear(&g_odes[i].c[j]);
    }

    for (int i = 0; i < g_nebases; i++) {
        poly_clear(&g_ebases[i].Q);
        poly_clear(&g_ebases[i].Qp);
        rat_clear(&g_ebases[i].Q_rat);
        rat_clear(&g_ebases[i].Qp_rat);
        k2_clear(&g_ebases[i].R);
    }
    printf("SUMMARY: %d/%d PROVED, %d FAILED\n", passed, total, failed);
    return (failed == 0 && total > 0) ? 0 : 1;
}
