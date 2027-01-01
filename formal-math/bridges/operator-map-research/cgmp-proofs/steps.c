#include "steps.h"
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Normalize UTF-8 composition symbol U+2218 (0xE2 0x88 0x98) to '_' and strip spaces */
static void normalize_op_str(const char *src, char *dst, size_t dst_sz) {
    size_t j = 0;
    for (size_t i = 0; src[i] && j + 1 < dst_sz; ) {
        unsigned char c = (unsigned char)src[i];
        if (c == 0xE2 && (unsigned char)src[i + 1] == 0x88 && (unsigned char)src[i + 2] == 0x98) {
            dst[j++] = '_';
            i += 3;
        } else if (isspace(c)) {
            i++;
        } else {
            dst[j++] = (char)c;
            i++;
        }
    }
    dst[j] = '\0';
}

int steps_parse_fractal_word(const char *raw_word,
                             char *seed_out, size_t seed_sz,
                             char ops_out[][128], size_t max_ops,
                             size_t *n_ops_out) {
    char cur[2048];
    strncpy(cur, raw_word, sizeof(cur) - 1);
    cur[sizeof(cur) - 1] = '\0';

    char rev_ops[MAX_WORD_OPS][128];
    size_t n = 0;

    for (;;) {
        /* trim whitespace */
        char *s = cur;
        while (*s && isspace((unsigned char)*s)) s++;
        size_t len = strlen(s);
        while (len > 0 && isspace((unsigned char)s[len - 1])) s[--len] = '\0';
        if (len == 0) return 0;

        char *lp = strchr(s, '(');
        if (!lp) {
            /* Base seed */
            if (len + 1 > seed_sz) return 0;
            memcpy(seed_out, s, len + 1);
            break;
        }
        if (s[len - 1] != ')') return 0;
        if (n >= max_ops || n >= MAX_WORD_OPS) return 0;

        size_t prefix_len = (size_t)(lp - s);
        char prefix[128];
        if (prefix_len == 0 || prefix_len >= sizeof(prefix)) return 0;
        memcpy(prefix, s, prefix_len);
        prefix[prefix_len] = '\0';

        /* Interior between first '(' and last ')' */
        char interior[2048];
        size_t int_len = len - prefix_len - 2;
        if (int_len >= sizeof(interior)) return 0;
        memcpy(interior, lp + 1, int_len);
        interior[int_len] = '\0';

        if (strcmp(prefix, "Fix") == 0) {
            /* Split interior at top-level ';' */
            int depth = 0;
            char *semi = NULL;
            for (size_t i = 0; interior[i]; i++) {
                if (interior[i] == '(') depth++;
                else if (interior[i] == ')') depth--;
                else if (interior[i] == ';' && depth == 0) {
                    semi = &interior[i];
                    break;
                }
            }
            if (!semi) return 0;
            *semi = '\0';
            char body_norm[120];
            normalize_op_str(semi + 1, body_norm, sizeof(body_norm));
            snprintf(rev_ops[n], sizeof(rev_ops[n]), "Fix:%s", body_norm);
            n++;
            memcpy(cur, interior, strlen(interior) + 1);
        } else {
            normalize_op_str(prefix, rev_ops[n], sizeof(rev_ops[n]));
            n++;
            memcpy(cur, interior, strlen(interior) + 1);
        }
    }

    for (size_t i = 0; i < n; i++) {
        strncpy(ops_out[i], rev_ops[n - 1 - i], 127);
        ops_out[i][127] = '\0';
    }
    *n_ops_out = n;
    return 1;
}

/* ==================== Helpers to build exact DilOp / MahOp ==================== */

static void dil_add_q_term(DilOp *op, unsigned int d_ord, const mpq_t scale, const mpq_t val) {
    mpq_t zero_r;
    mpq_init(zero_r);
    mpq_set_ui(zero_r, 0, 1);
    Rat r; rat_init(&r);
    rat_set_q(&r, val);
    ExpRat er; er_init(&er);
    er_add_term(&er, zero_r, &r);
    dil_add_term(op, d_ord, scale, &er);
    er_clear(&er); rat_clear(&r); mpq_clear(zero_r);
}

static void dil_add_si_term(DilOp *op, unsigned int d_ord, const mpq_t scale, long num, unsigned long den) {
    mpq_t q;
    mpq_init(q);
    mpq_set_si(q, num, den);
    mpq_canonicalize(q);
    dil_add_q_term(op, d_ord, scale, q);
    mpq_clear(q);
}

static void dil_add_x_term(DilOp *op, unsigned int d_ord, const mpq_t scale, const mpq_t coeff_x) {
    mpq_t zero_r;
    mpq_init(zero_r);
    mpq_set_ui(zero_r, 0, 1);
    Poly p; poly_init(&p);
    poly_set_coeff_q(&p, 1, coeff_x);
    Rat r; rat_init(&r);
    rat_set_poly(&r, &p);
    ExpRat er; er_init(&er);
    er_add_term(&er, zero_r, &r);
    dil_add_term(op, d_ord, scale, &er);
    er_clear(&er); rat_clear(&r); poly_clear(&p); mpq_clear(zero_r);
}

static void dil_add_invx_term(DilOp *op, unsigned int d_ord, const mpq_t scale, const mpq_t coeff) {
    mpq_t zero_r, one;
    mpq_init(zero_r); mpq_init(one);
    mpq_set_ui(zero_r, 0, 1);
    mpq_set_ui(one, 1, 1);
    Poly pn, pd; poly_init(&pn); poly_init(&pd);
    poly_set_q(&pn, coeff);
    poly_set_coeff_q(&pd, 1, one);
    Rat r; rat_init(&r);
    rat_set_frac(&r, &pn, &pd);
    ExpRat er; er_init(&er);
    er_add_term(&er, zero_r, &r);
    dil_add_term(op, d_ord, scale, &er);
    er_clear(&er); rat_clear(&r); poly_clear(&pn); poly_clear(&pd);
    mpq_clear(zero_r); mpq_clear(one);
}

static void make_dil_id(DilOp *op) {
    mpq_t one; mpq_init(one); mpq_set_ui(one, 1, 1);
    dil_zero(op);
    dil_add_si_term(op, 0, one, 1, 1);
    mpq_clear(one);
}

static void make_dil_D(DilOp *op) {
    mpq_t one; mpq_init(one); mpq_set_ui(one, 1, 1);
    dil_zero(op);
    dil_add_si_term(op, 1, one, 1, 1);
    mpq_clear(one);
}

static void make_dil_DXD(DilOp *op) {
    /* x D^2 + D */
    mpq_t one; mpq_init(one); mpq_set_ui(one, 1, 1);
    dil_zero(op);
    dil_add_x_term(op, 2, one, one);
    dil_add_si_term(op, 1, one, 1, 1);
    mpq_clear(one);
}

static void make_dil_invx(DilOp *op) {
    mpq_t one; mpq_init(one); mpq_set_ui(one, 1, 1);
    dil_zero(op);
    dil_add_invx_term(op, 0, one, one);
    mpq_clear(one);
}

static void make_dil_one_minus_Sq(DilOp *op, const mpq_t q, int wpow) {
    mpq_t one, c; mpq_init(one); mpq_init(c);
    mpq_set_ui(one, 1, 1);
    mpq_set_ui(c, 1, 1);
    for (int i = 0; i < wpow; i++) mpq_mul(c, c, q);
    mpq_neg(c, c);
    dil_zero(op);
    dil_add_si_term(op, 0, one, 1, 1);
    dil_add_q_term(op, 0, q, c);
    mpq_clear(one); mpq_clear(c);
}

/* Parse "a" or "a^e" into mpq_t out */
static int parse_frac_pow(mpq_t out, const char *s) {
    const char *hat = strchr(s, '^');
    if (!hat) return mpq_parse_exact(out, s);
    char base_s[128];
    size_t bl = (size_t)(hat - s);
    if (bl == 0 || bl >= sizeof(base_s)) return 0;
    memcpy(base_s, s, bl);
    base_s[bl] = '\0';
    mpq_t base; mpq_init(base);
    if (!mpq_parse_exact(base, base_s)) { mpq_clear(base); return 0; }
    char *end = NULL;
    long e = strtol(hat + 1, &end, 10);
    if (*end != '\0' || e < 0 || e > 20) { mpq_clear(base); return 0; }
    mpq_set_ui(out, 1, 1);
    for (long i = 0; i < e; i++) mpq_mul(out, out, base);
    mpq_clear(base);
    return 1;
}

static int push_dil(DilStepSpec *out, size_t max_steps, size_t *cnt,
                    const char *label, const DilOp *B, const DilOp *A) {
    if (*cnt >= max_steps) return 0;
    DilStepSpec *s = &out[*cnt];
    snprintf(s->label, sizeof(s->label), "%.*s", (int)(sizeof(s->label) - 1), label);
    dil_init(&s->B); dil_set(&s->B, B);
    dil_init(&s->A); dil_set(&s->A, A);
    (*cnt)++;
    return 1;
}

static void free_dil_specs(DilStepSpec *out, size_t cnt) {
    for (size_t i = 0; i < cnt; i++) {
        dil_clear(&out[i].B);
        dil_clear(&out[i].A);
    }
}

int steps_expand_dil(int is_ogf, const char ops[][128], size_t n_ops, int oneshot_j2,
                     DilStepSpec *out, size_t max_steps, size_t *n_steps_out) {
    size_t cnt = 0;
    mpq_t beta, one;
    mpq_init(beta); mpq_init(one);
    mpq_set_ui(beta, 0, 1);
    mpq_set_ui(one, 1, 1);

    DilOp ID, D_op, DXD, INVX, B, A, tmp1, tmp2;
    dil_init(&ID); dil_init(&D_op); dil_init(&DXD); dil_init(&INVX);
    dil_init(&B); dil_init(&A); dil_init(&tmp1); dil_init(&tmp2);
    make_dil_id(&ID);
    make_dil_D(&D_op);
    make_dil_DXD(&DXD);
    make_dil_invx(&INVX);

    int ok = 1;
    for (size_t oi = 0; oi < n_ops && ok; oi++) {
        char op[128];
        normalize_op_str(ops[oi], op, sizeof(op));

        /* 1. Dq_<q> */
        if (strncmp(op, "Dq_", 3) == 0) {
            mpq_t q, omq; mpq_init(q); mpq_init(omq);
            if (!mpq_parse_exact(q, op + 3)) { ok = 0; }
            else {
                mpq_sub(omq, one, q);
                make_dil_one_minus_Sq(&B, q, 0);
                dil_zero(&A);
                dil_add_x_term(&A, 0, one, omq);
                ok = push_dil(out, max_steps, &cnt, op, &B, &A);
            }
            mpq_clear(q); mpq_clear(omq);
            continue;
        }

        /* 2. Fractional integrals J12, J13, or J/J2 when beta != 0 */
        int is_frac_int = (strcmp(op, "J12") == 0 || strcmp(op, "J13") == 0 ||
                           (mpq_sgn(beta) != 0 && (strcmp(op, "J") == 0 || strcmp(op, "J2") == 0)));
        if (is_frac_int) {
            mpq_t alpha, nb, m_q;
            mpq_init(alpha); mpq_init(nb); mpq_init(m_q);
            if (strcmp(op, "J12") == 0) mpq_set_si(alpha, 1, 2);
            else if (strcmp(op, "J13") == 0) mpq_set_si(alpha, 1, 3);
            else if (strcmp(op, "J") == 0) mpq_set_si(alpha, 1, 1);
            else mpq_set_si(alpha, 2, 1);
            mpq_add(nb, beta, alpha);
            mpz_t mz; mpz_init(mz);
            mpz_fdiv_q(mz, mpq_numref(nb), mpq_denref(nb));
            long m = mpz_get_si(mz);
            mpq_set_z(m_q, mz);
            mpq_sub(beta, nb, m_q);
            mpz_clear(mz);
            mpq_clear(alpha); mpq_clear(nb); mpq_clear(m_q);

            for (long idx = 0; idx < m && ok; idx++) {
                char lbl[256];
                snprintf(lbl, sizeof(lbl), "%.60s_step%ld", op, idx);
                ok = push_dil(out, max_steps, &cnt, lbl, &ID, is_ogf ? &DXD : &D_op);
            }
            continue;
        }

        /* 3. H */
        if (strcmp(op, "H") == 0) {
            dil_zero(&A);
            dil_add_x_term(&A, 1, one, one);
            dil_add_q_term(&A, 0, one, beta);
            ok = push_dil(out, max_steps, &cnt, "H", &ID, &A);
            continue;
        }

        /* 4. Mx */
        if (strcmp(op, "Mx") == 0) {
            if (mpq_sgn(beta) == 0) {
                ok = push_dil(out, max_steps, &cnt, "Mx", &ID, is_ogf ? &D_op : &INVX);
            } else {
                mpq_t b1; mpq_init(b1);
                mpq_add(b1, beta, one);
                dil_zero(&B);
                dil_add_x_term(&B, 1, one, one);
                dil_add_q_term(&B, 0, one, b1);
                mpq_clear(b1);
                ok = push_dil(out, max_steps, &cnt, "Mx_beta", &B, is_ogf ? &DXD : &D_op);
            }
            continue;
        }

        /* Remaining ops require beta == 0 */
        if (mpq_sgn(beta) != 0) { ok = 0; break; }

        /* 5. J */
        if (strcmp(op, "J") == 0) {
            ok = push_dil(out, max_steps, &cnt, "J", &ID, is_ogf ? &DXD : &D_op);
            continue;
        }

        /* 6. J2 */
        if (strcmp(op, "J2") == 0) {
            if (is_ogf) {
                ok = push_dil(out, max_steps, &cnt, "J2_1", &ID, &DXD) &&
                     push_dil(out, max_steps, &cnt, "J2_2", &ID, &DXD);
            } else {
                dil_zero(&A);
                dil_add_si_term(&A, 2, one, 1, 1);
                ok = push_dil(out, max_steps, &cnt, "J2", &ID, &A);
            }
            continue;
        }

        /* 7. S_<a> */
        if (strncmp(op, "S_", 2) == 0) {
            mpq_t a; mpq_init(a);
            if (!mpq_parse_exact(a, op + 2) || mpq_sgn(a) <= 0) { ok = 0; }
            else {
                dil_zero(&B);
                dil_add_si_term(&B, 0, a, 1, 1);
                ok = push_dil(out, max_steps, &cnt, op, &B, &ID);
            }
            mpq_clear(a);
            continue;
        }

        /* 8. Jq_<q> */
        if (strncmp(op, "Jq_", 3) == 0) {
            mpq_t q, omq, inv_omq, neg_inv, neg_q_inv;
            mpq_init(q); mpq_init(omq); mpq_init(inv_omq); mpq_init(neg_inv); mpq_init(neg_q_inv);
            if (!mpq_parse_exact(q, op + 3) || mpq_sgn(q) <= 0 || mpq_cmp(q, one) == 0) {
                ok = 0;
            } else {
                mpq_sub(omq, one, q);
                mpq_inv(inv_omq, omq);
                mpq_neg(neg_inv, inv_omq);
                mpq_mul(neg_q_inv, neg_inv, q);
                dil_zero(&A);
                if (is_ogf) {
                    dil_add_q_term(&A, 1, one, inv_omq);
                    dil_add_q_term(&A, 1, q, neg_q_inv);
                } else {
                    dil_add_invx_term(&A, 0, one, inv_omq);
                    dil_add_invx_term(&A, 0, q, neg_inv);
                }
                ok = push_dil(out, max_steps, &cnt, op, &ID, &A);
            }
            mpq_clear(q); mpq_clear(omq); mpq_clear(inv_omq); mpq_clear(neg_inv); mpq_clear(neg_q_inv);
            continue;
        }

        /* 9. D */
        if (strcmp(op, "D") == 0) {
            if (!is_ogf) {
                ok = push_dil(out, max_steps, &cnt, "D", &D_op, &ID);
            } else {
                ok = push_dil(out, max_steps, &cnt, "D_ogf_1", &D_op, &INVX) &&
                     push_dil(out, max_steps, &cnt, "D_ogf_2", &D_op, &ID);
            }
            continue;
        }

        /* 10. Fix:<body_str> */
        if (strncmp(op, "Fix:", 4) == 0) {
            const char *body = op + 4;
            char lbl1[144], lbl2[144], lbl3[144], lbl4[144];
            snprintf(lbl1, sizeof(lbl1), "%s_1", op);
            snprintf(lbl2, sizeof(lbl2), "%s_2", op);
            snprintf(lbl3, sizeof(lbl3), "%s_3", op);
            snprintf(lbl4, sizeof(lbl4), "%s_4", op);

            if (!is_ogf) {
                /* ---- EGF Fix ---- */
                if (strcmp(body, "Mx") == 0) {
                    mpq_t m1; mpq_init(m1); mpq_set_si(m1, -1, 1);
                    dil_zero(&A);
                    dil_add_si_term(&A, 0, one, 1, 1);
                    dil_add_x_term(&A, 0, one, m1);
                    mpq_clear(m1);
                    ok = push_dil(out, max_steps, &cnt, op, &ID, &A);
                } else if (strncmp(body, "Mx_S_", 5) == 0) {
                    mpq_t a, m1; mpq_init(a); mpq_init(m1); mpq_set_si(m1, -1, 1);
                    if (!mpq_parse_exact(a, body + 5)) { ok = 0; }
                    else {
                        dil_zero(&A);
                        dil_add_si_term(&A, 0, one, 1, 1);
                        dil_add_x_term(&A, 0, a, m1);
                        ok = push_dil(out, max_steps, &cnt, op, &ID, &A);
                    }
                    mpq_clear(a); mpq_clear(m1);
                } else if (strcmp(body, "J") == 0) {
                    dil_zero(&A);
                    dil_add_si_term(&A, 1, one, 1, 1);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    ok = push_dil(out, max_steps, &cnt, op, &D_op, &A);
                } else if (strncmp(body, "J_S_", 4) == 0) {
                    mpq_t a; mpq_init(a);
                    if (!mpq_parse_exact(a, body + 4)) { ok = 0; }
                    else {
                        dil_zero(&A);
                        dil_add_si_term(&A, 1, one, 1, 1);
                        dil_add_si_term(&A, 0, a, -1, 1);
                        ok = push_dil(out, max_steps, &cnt, op, &D_op, &A);
                    }
                    mpq_clear(a);
                } else if (strcmp(body, "J+J_S_1/2") == 0 || strcmp(body, "J+J_S_1/3") == 0) {
                    mpq_t a; mpq_init(a);
                    mpq_set_si(a, 1, strstr(body, "1/2") ? 2 : 3);
                    dil_zero(&A);
                    dil_add_si_term(&A, 1, one, 1, 1);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    dil_add_si_term(&A, 0, a, -1, 1);
                    mpq_clear(a);
                    ok = push_dil(out, max_steps, &cnt, op, &D_op, &A);
                } else if (strcmp(body, "J2") == 0) {
                    dil_zero(&A);
                    dil_add_si_term(&A, 2, one, 1, 1);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    if (oneshot_j2) {
                        dil_zero(&B);
                        dil_add_si_term(&B, 2, one, 1, 1);
                        ok = push_dil(out, max_steps, &cnt, "Fix:J2_D2", &B, &A);
                    } else {
                        ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &ID) &&
                             push_dil(out, max_steps, &cnt, lbl2, &D_op, &A);
                    }
                } else if (strncmp(body, "J2_S_", 5) == 0) {
                    mpq_t a; mpq_init(a);
                    if (!mpq_parse_exact(a, body + 5)) { ok = 0; }
                    else {
                        dil_zero(&A);
                        dil_add_si_term(&A, 2, one, 1, 1);
                        dil_add_si_term(&A, 0, a, -1, 1);
                        ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &ID) &&
                             push_dil(out, max_steps, &cnt, lbl2, &D_op, &A);
                    }
                    mpq_clear(a);
                } else if (strcmp(body, "H_J") == 0) {
                    dil_set(&A, &DXD);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &INVX) &&
                         push_dil(out, max_steps, &cnt, lbl2, &D_op, &A);
                } else if (strncmp(body, "Jq_", 3) == 0 && strstr(body, "_S_") == NULL) {
                    mpq_t q, neg_omq; mpq_init(q); mpq_init(neg_omq);
                    if (!mpq_parse_exact(q, body + 3)) { ok = 0; }
                    else {
                        mpq_sub(neg_omq, q, one); /* -(1 - q) */
                        make_dil_one_minus_Sq(&B, q, 0);
                        dil_zero(&A);
                        dil_add_si_term(&A, 0, one, 1, 1);
                        dil_add_x_term(&A, 0, one, neg_omq);
                        dil_add_si_term(&A, 0, q, -1, 1);
                        ok = push_dil(out, max_steps, &cnt, op, &B, &A);
                    }
                    mpq_clear(q); mpq_clear(neg_omq);
                } else if (strncmp(body, "Jq_", 3) == 0 && strstr(body, "_S_") != NULL) {
                    const char *sep = strstr(body, "_S_");
                    char qs[64];
                    size_t ql = (size_t)(sep - (body + 3));
                    if (ql == 0 || ql >= sizeof(qs)) { ok = 0; }
                    else {
                        memcpy(qs, body + 3, ql); qs[ql] = '\0';
                        mpq_t q, a, neg_omq; mpq_init(q); mpq_init(a); mpq_init(neg_omq);
                        if (!mpq_parse_exact(q, qs) || !parse_frac_pow(a, sep + 3)) { ok = 0; }
                        else {
                            mpq_sub(neg_omq, q, one);
                            make_dil_one_minus_Sq(&B, q, 0);
                            dil_zero(&A);
                            dil_add_si_term(&A, 0, one, 1, 1);
                            dil_add_si_term(&A, 0, q, -1, 1);
                            dil_add_x_term(&A, 0, a, neg_omq);
                            ok = push_dil(out, max_steps, &cnt, op, &B, &A);
                        }
                        mpq_clear(q); mpq_clear(a); mpq_clear(neg_omq);
                    }
                } else if (strcmp(body, "J+Jq_1/2") == 0) {
                    mpq_t q, mhalf; mpq_init(q); mpq_init(mhalf);
                    mpq_set_si(q, 1, 2); mpq_set_si(mhalf, -1, 2);
                    make_dil_one_minus_Sq(&B, q, 1);
                    /* A = (1 - 1/2 S_{1/2})(D - 1) - (1/2 + (x/2) D) */
                    dil_zero(&tmp1);
                    dil_add_si_term(&tmp1, 1, one, 1, 1);
                    dil_add_si_term(&tmp1, 0, one, -1, 1);
                    dil_compose(&A, &B, &tmp1);
                    dil_add_si_term(&A, 0, one, -1, 2);
                    dil_add_x_term(&A, 1, one, mhalf);
                    mpq_clear(q); mpq_clear(mhalf);
                    ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &ID) &&
                         push_dil(out, max_steps, &cnt, lbl2, &B, &A);
                } else {
                    ok = 0;
                }
            } else {
                /* ---- OGF Fix ---- */
                if (strcmp(body, "Mx") == 0) {
                    dil_zero(&A);
                    dil_add_si_term(&A, 1, one, 1, 1);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    ok = push_dil(out, max_steps, &cnt, op, &D_op, &A);
                } else if (strncmp(body, "Mx_S_", 5) == 0) {
                    mpq_t a; mpq_init(a);
                    if (!mpq_parse_exact(a, body + 5)) { ok = 0; }
                    else {
                        dil_zero(&A);
                        dil_add_si_term(&A, 1, one, 1, 1);
                        dil_add_si_term(&A, 0, a, -1, 1);
                        ok = push_dil(out, max_steps, &cnt, op, &D_op, &A);
                    }
                    mpq_clear(a);
                } else if (strcmp(body, "J") == 0) {
                    dil_set(&A, &DXD);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &INVX) &&
                         push_dil(out, max_steps, &cnt, lbl2, &D_op, &A);
                } else if (strncmp(body, "J_S_", 4) == 0) {
                    mpq_t a; mpq_init(a);
                    if (!mpq_parse_exact(a, body + 4)) { ok = 0; }
                    else {
                        dil_set(&A, &DXD);
                        dil_add_si_term(&A, 0, a, -1, 1);
                        ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &INVX) &&
                             push_dil(out, max_steps, &cnt, lbl2, &D_op, &A);
                    }
                    mpq_clear(a);
                } else if (strcmp(body, "J+J_S_1/2") == 0 || strcmp(body, "J+J_S_1/3") == 0) {
                    mpq_t a; mpq_init(a);
                    mpq_set_si(a, 1, strstr(body, "1/2") ? 2 : 3);
                    dil_set(&A, &DXD);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    dil_add_si_term(&A, 0, a, -1, 1);
                    mpq_clear(a);
                    ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &INVX) &&
                         push_dil(out, max_steps, &cnt, lbl2, &D_op, &A);
                } else if (strcmp(body, "J2") == 0) {
                    dil_compose(&A, &DXD, &DXD);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &INVX) &&
                         push_dil(out, max_steps, &cnt, lbl2, &D_op, &ID) &&
                         push_dil(out, max_steps, &cnt, lbl3, &D_op, &INVX) &&
                         push_dil(out, max_steps, &cnt, lbl4, &D_op, &A);
                } else if (strncmp(body, "J2_S_", 5) == 0) {
                    mpq_t a; mpq_init(a);
                    if (!mpq_parse_exact(a, body + 5)) { ok = 0; }
                    else {
                        dil_compose(&A, &DXD, &DXD);
                        dil_add_si_term(&A, 0, a, -1, 1);
                        ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &INVX) &&
                             push_dil(out, max_steps, &cnt, lbl2, &D_op, &ID) &&
                             push_dil(out, max_steps, &cnt, lbl3, &D_op, &INVX) &&
                             push_dil(out, max_steps, &cnt, lbl4, &D_op, &A);
                    }
                    mpq_clear(a);
                } else if (strcmp(body, "H_J") == 0) {
                    /* D * (x D) * (x D) - 1 */
                    dil_zero(&tmp1);
                    dil_add_x_term(&tmp1, 1, one, one);
                    dil_compose(&tmp2, &D_op, &tmp1);
                    dil_compose(&A, &tmp2, &tmp1);
                    dil_add_si_term(&A, 0, one, -1, 1);
                    ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &INVX) &&
                         push_dil(out, max_steps, &cnt, lbl2, &D_op, &INVX) &&
                         push_dil(out, max_steps, &cnt, lbl3, &D_op, &A);
                } else if (strncmp(body, "Jq_", 3) == 0 && strstr(body, "_S_") == NULL) {
                    mpq_t q, neg_q, neg_omq; mpq_init(q); mpq_init(neg_q); mpq_init(neg_omq);
                    if (!mpq_parse_exact(q, body + 3)) { ok = 0; }
                    else {
                        mpq_neg(neg_q, q);
                        mpq_sub(neg_omq, q, one);
                        make_dil_one_minus_Sq(&B, q, 1);
                        dil_zero(&A);
                        dil_add_si_term(&A, 1, one, 1, 1);
                        dil_add_q_term(&A, 1, q, neg_q);
                        dil_add_q_term(&A, 0, one, neg_omq);
                        ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &ID) &&
                             push_dil(out, max_steps, &cnt, lbl2, &B, &A);
                    }
                    mpq_clear(q); mpq_clear(neg_q); mpq_clear(neg_omq);
                } else if (strncmp(body, "Jq_", 3) == 0 && strstr(body, "_S_") != NULL) {
                    const char *sep = strstr(body, "_S_");
                    char qs[64];
                    size_t ql = (size_t)(sep - (body + 3));
                    if (ql == 0 || ql >= sizeof(qs)) { ok = 0; }
                    else {
                        memcpy(qs, body + 3, ql); qs[ql] = '\0';
                        mpq_t q, a, neg_q, neg_omq;
                        mpq_init(q); mpq_init(a); mpq_init(neg_q); mpq_init(neg_omq);
                        if (!mpq_parse_exact(q, qs) || !parse_frac_pow(a, sep + 3)) { ok = 0; }
                        else {
                            mpq_neg(neg_q, q);
                            mpq_sub(neg_omq, q, one);
                            make_dil_one_minus_Sq(&B, q, 1);
                            dil_zero(&A);
                            dil_add_si_term(&A, 1, one, 1, 1);
                            dil_add_q_term(&A, 1, q, neg_q);
                            dil_add_q_term(&A, 0, a, neg_omq);
                            ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &ID) &&
                                 push_dil(out, max_steps, &cnt, lbl2, &B, &A);
                        }
                        mpq_clear(q); mpq_clear(a); mpq_clear(neg_q); mpq_clear(neg_omq);
                    }
                } else if (strcmp(body, "J+Jq_1/2") == 0) {
                    mpq_t q, mhalf; mpq_init(q); mpq_init(mhalf);
                    mpq_set_si(q, 1, 2); mpq_set_si(mhalf, -1, 2);
                    make_dil_one_minus_Sq(&B, q, 1);
                    dil_set(&tmp1, &DXD);
                    dil_add_si_term(&tmp1, 0, one, -1, 1);
                    dil_compose(&A, &B, &tmp1);
                    dil_add_si_term(&A, 0, one, -1, 2);
                    dil_add_x_term(&A, 1, one, mhalf);
                    mpq_clear(q); mpq_clear(mhalf);
                    ok = push_dil(out, max_steps, &cnt, lbl1, &D_op, &INVX) &&
                         push_dil(out, max_steps, &cnt, lbl2, &D_op, &ID) &&
                         push_dil(out, max_steps, &cnt, lbl3, &B, &A);
                } else {
                    ok = 0;
                }
            }
            continue;
        }

        ok = 0;
    }

    mpq_clear(beta); mpq_clear(one);
    dil_clear(&ID); dil_clear(&D_op); dil_clear(&DXD); dil_clear(&INVX);
    dil_clear(&B); dil_clear(&A); dil_clear(&tmp1); dil_clear(&tmp2);

    if (!ok) {
        free_dil_specs(out, cnt);
        *n_steps_out = 0;
        return 0;
    }
    *n_steps_out = cnt;
    return 1;
}

/* ==================== Mahler step expansion ==================== */

static int push_mah(MahStepSpec *out, size_t max_steps, size_t *cnt,
                    const char *label, const MahOp *B, const MahOp *A) {
    if (*cnt >= max_steps) return 0;
    MahStepSpec *s = &out[*cnt];
    snprintf(s->label, sizeof(s->label), "%.*s", (int)(sizeof(s->label) - 1), label);
    mah_init(&s->B, B->k); mah_set(&s->B, B);
    mah_init(&s->A, A->k); mah_set(&s->A, A);
    (*cnt)++;
    return 1;
}

int steps_expand_mah(unsigned long k, const char ops[][128], size_t n_ops,
                     MahStepSpec *out, size_t max_steps, size_t *n_steps_out) {
    size_t cnt = 0;
    MahOp ID, D_op, SIG, A;
    mah_init(&ID, k); mah_init(&D_op, k); mah_init(&SIG, k); mah_init(&A, k);

    Rat r1, rm1, rx, rmx, rinvx, r1mx;
    rat_init(&r1); rat_init(&rm1); rat_init(&rx); rat_init(&rmx); rat_init(&rinvx); rat_init(&r1mx);
    rat_set_si(&r1, 1, 1);
    rat_set_si(&rm1, -1, 1);

    Poly px, pmx, p1mx, p1;
    poly_init(&px); poly_init(&pmx); poly_init(&p1mx); poly_init(&p1);
    mpq_t q1, qm1; mpq_init(q1); mpq_init(qm1);
    mpq_set_si(q1, 1, 1); mpq_set_si(qm1, -1, 1);
    poly_set_coeff_q(&px, 1, q1);
    poly_set_coeff_q(&pmx, 1, qm1);
    poly_set_coeff_q(&p1mx, 0, q1); poly_set_coeff_q(&p1mx, 1, qm1);
    poly_set_si(&p1, 1, 1);
    rat_set_poly(&rx, &px);
    rat_set_poly(&rmx, &pmx);
    rat_set_poly(&r1mx, &p1mx);
    rat_set_frac(&rinvx, &p1, &px);

    mah_add_term(&ID, 0, 0, &r1);
    mah_add_term(&D_op, 1, 0, &r1);
    mah_add_term(&SIG, 0, 1, &r1);

    int ok = 1;
    for (size_t oi = 0; oi < n_ops && ok; oi++) {
        char op[128];
        normalize_op_str(ops[oi], op, sizeof(op));
        mah_zero(&A);
        if (strcmp(op, "J") == 0) {
            ok = push_mah(out, max_steps, &cnt, "J", &ID, &D_op);
        } else if (strcmp(op, "J2") == 0) {
            mah_add_term(&A, 2, 0, &r1);
            ok = push_mah(out, max_steps, &cnt, "J2", &ID, &A);
        } else if (strcmp(op, "Mx") == 0) {
            mah_add_term(&A, 0, 0, &rinvx);
            ok = push_mah(out, max_steps, &cnt, "Mx", &ID, &A);
        } else if (strcmp(op, "H") == 0) {
            mah_add_term(&A, 1, 0, &rx);
            ok = push_mah(out, max_steps, &cnt, "H", &ID, &A);
        } else if (strcmp(op, "D") == 0) {
            ok = push_mah(out, max_steps, &cnt, "D", &D_op, &ID);
        } else if (strcmp(op, "sigma") == 0) {
            ok = push_mah(out, max_steps, &cnt, "sigma", &SIG, &ID);
        } else if (strcmp(op, "Fix:Mx") == 0) {
            mah_add_term(&A, 0, 0, &r1mx);
            ok = push_mah(out, max_steps, &cnt, "Fix:Mx", &ID, &A);
        } else if (strcmp(op, "Fix:J") == 0) {
            mah_add_term(&A, 1, 0, &r1);
            mah_add_term(&A, 0, 0, &rm1);
            ok = push_mah(out, max_steps, &cnt, "Fix:J", &D_op, &A);
        } else if (strcmp(op, "Fix:J2") == 0) {
            mah_add_term(&A, 2, 0, &r1);
            mah_add_term(&A, 0, 0, &rm1);
            ok = push_mah(out, max_steps, &cnt, "Fix:J2_1", &D_op, &ID) &&
                 push_mah(out, max_steps, &cnt, "Fix:J2_2", &D_op, &A);
        } else if (strcmp(op, "Fix:Mx_sigma") == 0) {
            mah_add_term(&A, 0, 0, &r1);
            mah_add_term(&A, 0, 1, &rmx);
            ok = push_mah(out, max_steps, &cnt, "Fix:Mx_sigma", &ID, &A);
        } else if (strcmp(op, "Fix:J_sigma") == 0) {
            mah_add_term(&A, 1, 0, &r1);
            mah_add_term(&A, 0, 1, &rm1);
            ok = push_mah(out, max_steps, &cnt, "Fix:J_sigma", &D_op, &A);
        } else {
            ok = 0;
        }
    }

    mpq_clear(q1); mpq_clear(qm1);
    poly_clear(&px); poly_clear(&pmx); poly_clear(&p1mx); poly_clear(&p1);
    rat_clear(&r1); rat_clear(&rm1); rat_clear(&rx); rat_clear(&rmx);
    rat_clear(&rinvx); rat_clear(&r1mx);
    mah_clear(&ID); mah_clear(&D_op); mah_clear(&SIG); mah_clear(&A);

    if (!ok) {
        for (size_t i = 0; i < cnt; i++) {
            mah_clear(&out[i].B);
            mah_clear(&out[i].A);
        }
        *n_steps_out = 0;
        return 0;
    }
    *n_steps_out = cnt;
    return 1;
}
