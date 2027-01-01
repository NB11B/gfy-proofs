#include "ore.h"
#include "seeds.h"
#include "steps.h"
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TOK_BUF 131072

static char g_tok[TOK_BUF];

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
            fprintf(stderr, "PARSE ERROR: token exceeds buffer\n");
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

static int expect_kw(FILE *fp, const char *kw) {
    if (!expect_tok(fp, g_tok, sizeof(g_tok))) return 0;
    if (strcmp(g_tok, kw) != 0) {
        fprintf(stderr, "PARSE ERROR: expected '%s', got '%s'\n", kw, g_tok);
        return 0;
    }
    return 1;
}

static int parse_long(const char *s, long *out) {
    if (!s || !*s) return 0;
    char *end = NULL;
    long v = strtol(s, &end, 10);
    if (*end != '\0') return 0;
    *out = v;
    return 1;
}

static int read_poly(FILE *fp, Poly *p) {
    if (!expect_tok(fp, g_tok, sizeof(g_tok))) return 0;
    long deg = -2;
    if (!parse_long(g_tok, &deg) || deg < -1 || deg > 10000) {
        fprintf(stderr, "PARSE ERROR: invalid poly degree '%s'\n", g_tok);
        return 0;
    }
    poly_zero(p);
    if (deg == -1) return 1;
    mpq_t q;
    mpq_init(q);
    for (long i = 0; i <= deg; i++) {
        if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !mpq_parse_exact(q, g_tok)) {
            fprintf(stderr, "PARSE ERROR: invalid rational '%s'\n", g_tok);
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
    Poly num, den;
    poly_init(&num); poly_init(&den);
    if (!expect_kw(fp, "N") || !read_poly(fp, &num) ||
        !expect_kw(fp, "D") || !read_poly(fp, &den) ||
        poly_is_zero(&den)) {
        poly_clear(&num); poly_clear(&den);
        return 0;
    }
    rat_set_frac(r, &num, &den);
    poly_clear(&num); poly_clear(&den);
    return 1;
}

static int read_er(FILE *fp, ExpRat *er) {
    er_zero(er);
    if (!expect_tok(fp, g_tok, sizeof(g_tok))) return 0;
    long n = -1;
    if (!parse_long(g_tok, &n) || n < 0 || n > 100000) {
        fprintf(stderr, "PARSE ERROR: invalid ExpRat term count '%s'\n", g_tok);
        return 0;
    }
    mpq_t rate;
    mpq_init(rate);
    Rat c;
    rat_init(&c);
    for (long i = 0; i < n; i++) {
        if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !mpq_parse_exact(rate, g_tok)) {
            fprintf(stderr, "PARSE ERROR: invalid ExpRat rate '%s'\n", g_tok);
            mpq_clear(rate); rat_clear(&c);
            return 0;
        }
        if (!read_rat(fp, &c)) {
            mpq_clear(rate); rat_clear(&c);
            return 0;
        }
        er_add_term(er, rate, &c);
    }
    mpq_clear(rate);
    rat_clear(&c);
    return 1;
}

static int read_dil_op(FILE *fp, DilOp *op) {
    dil_zero(op);
    if (!expect_tok(fp, g_tok, sizeof(g_tok))) return 0;
    long n = -1;
    if (!parse_long(g_tok, &n) || n < 0 || n > 100000) {
        fprintf(stderr, "PARSE ERROR: invalid DilOp term count '%s'\n", g_tok);
        return 0;
    }
    mpq_t scale;
    mpq_init(scale);
    ExpRat c;
    er_init(&c);
    for (long i = 0; i < n; i++) {
        long d = -1;
        if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &d) || d < 0 || d > 1000) {
            fprintf(stderr, "PARSE ERROR: invalid DilOp d_ord '%s'\n", g_tok);
            mpq_clear(scale); er_clear(&c);
            return 0;
        }
        if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !mpq_parse_exact(scale, g_tok) || mpq_sgn(scale) <= 0) {
            fprintf(stderr, "PARSE ERROR: invalid DilOp scale '%s'\n", g_tok);
            mpq_clear(scale); er_clear(&c);
            return 0;
        }
        if (!read_er(fp, &c)) {
            mpq_clear(scale); er_clear(&c);
            return 0;
        }
        dil_add_term(op, (unsigned int)d, scale, &c);
    }
    mpq_clear(scale);
    er_clear(&c);
    return 1;
}

static int read_mah_op(FILE *fp, MahOp *op) {
    mah_zero(op);
    if (!expect_tok(fp, g_tok, sizeof(g_tok))) return 0;
    long n = -1;
    if (!parse_long(g_tok, &n) || n < 0 || n > 100000) {
        fprintf(stderr, "PARSE ERROR: invalid MahOp term count '%s'\n", g_tok);
        return 0;
    }
    Rat c;
    rat_init(&c);
    for (long i = 0; i < n; i++) {
        long d = -1, sp = -1;
        if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &d) || d < 0 || d > 1000) {
            fprintf(stderr, "PARSE ERROR: invalid MahOp d_ord\n");
            rat_clear(&c);
            return 0;
        }
        if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &sp) || sp < 0 || sp > 64) {
            fprintf(stderr, "PARSE ERROR: invalid MahOp s_pow\n");
            rat_clear(&c);
            return 0;
        }
        if (!read_rat(fp, &c)) {
            rat_clear(&c);
            return 0;
        }
        mah_add_term(op, (unsigned int)d, (unsigned int)sp, &c);
    }
    rat_clear(&c);
    return 1;
}

/* ==================== Claims table ==================== */

typedef struct {
    char id[512];
    int is_mahler;
    unsigned long mahler_k;
    char seed_name[128];
    char ops[MAX_WORD_OPS][128];
    size_t n_ops;
    int has_eq;
    DilOp dil_L;
    ExpRat dil_R;
    MahOp mah_L;
    Rat mah_R;
} Claim;

typedef struct {
    Claim *items;
    size_t len;
    size_t cap;
} ClaimTable;

static void ct_init(ClaimTable *ct) {
    ct->items = NULL; ct->len = 0; ct->cap = 0;
}

static void ct_clear(ClaimTable *ct) {
    for (size_t i = 0; i < ct->len; i++) {
        if (ct->items[i].has_eq) {
            if (ct->items[i].is_mahler) {
                mah_clear(&ct->items[i].mah_L);
                rat_clear(&ct->items[i].mah_R);
            } else {
                dil_clear(&ct->items[i].dil_L);
                er_clear(&ct->items[i].dil_R);
            }
        }
    }
    free(ct->items);
    ct->items = NULL; ct->len = 0; ct->cap = 0;
}

static const Claim *ct_find(const ClaimTable *ct, const char *id) {
    for (size_t i = 0; i < ct->len; i++) {
        if (strcmp(ct->items[i].id, id) == 0) return &ct->items[i];
    }
    return NULL;
}

/* Read a line-delimited raw word (until newline) after WORD_RAW keyword */
static int read_rest_of_line(FILE *fp, char *buf, size_t bufsz) {
    int ch;
    while ((ch = fgetc(fp)) != EOF && (ch == ' ' || ch == '\t')) {}
    if (ch == EOF || ch == '\n') return 0;
    size_t i = 0;
    while (ch != EOF && ch != '\n' && ch != '\r') {
        if (i + 1 >= bufsz) return 0;
        buf[i++] = (char)ch;
        ch = fgetc(fp);
    }
    while (i > 0 && isspace((unsigned char)buf[i - 1])) i--;
    buf[i] = '\0';
    return i > 0;
}

static int ct_load(ClaimTable *ct, const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open claims file '%s'\n", path);
        return 0;
    }
    for (;;) {
        int r = next_tok(fp, g_tok, sizeof(g_tok));
        if (r < 0) { fclose(fp); return 0; }
        if (r == 0) break;
        if (strcmp(g_tok, "CLAIM") != 0) {
            fprintf(stderr, "CLAIMS PARSE ERROR in %s: expected CLAIM, got '%s'\n", path, g_tok);
            fclose(fp); return 0;
        }
        if (ct->len == ct->cap) {
            size_t nc = ct->cap ? ct->cap * 2 : 64;
            Claim *ni = realloc(ct->items, nc * sizeof(Claim));
            if (!ni) { fprintf(stderr, "FATAL: OOM\n"); exit(2); }
            ct->items = ni; ct->cap = nc;
        }
        Claim *c = &ct->items[ct->len];
        memset(c, 0, sizeof(*c));
        char mode[32];
        if (!expect_tok(fp, c->id, sizeof(c->id)) || !expect_tok(fp, mode, sizeof(mode))) {
            fclose(fp); return 0;
        }
        if (strcmp(mode, "DILATION") == 0) {
            c->is_mahler = 0;
        } else if (strcmp(mode, "MAHLER") == 0) {
            long k = -1;
            if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &k) || k < 2) {
                fclose(fp); return 0;
            }
            c->is_mahler = 1;
            c->mahler_k = (unsigned long)k;
        } else {
            fprintf(stderr, "CLAIMS PARSE ERROR: unknown mode '%s'\n", mode);
            fclose(fp); return 0;
        }

        if (!expect_tok(fp, c->seed_name, sizeof(c->seed_name))) { fclose(fp); return 0; }

        /* Either WORD_RAW <rest-of-line> (parsed in C!) or WORD_OPS <n> <op0> ... */
        if (!expect_tok(fp, g_tok, sizeof(g_tok))) { fclose(fp); return 0; }
        if (strcmp(g_tok, "WORD_RAW") == 0) {
            char raw[2048], parsed_seed[128];
            if (!read_rest_of_line(fp, raw, sizeof(raw))) {
                fprintf(stderr, "CLAIMS PARSE ERROR: empty WORD_RAW for %s\n", c->id);
                fclose(fp); return 0;
            }
            if (!steps_parse_fractal_word(raw, parsed_seed, sizeof(parsed_seed),
                                          c->ops, MAX_WORD_OPS, &c->n_ops)) {
                fprintf(stderr, "CLAIMS PARSE ERROR: failed to parse WORD_RAW '%s'\n", raw);
                fclose(fp); return 0;
            }
            if (strcmp(parsed_seed, c->seed_name) != 0) {
                fprintf(stderr, "CLAIMS PARSE ERROR: WORD_RAW seed '%s' != '%s'\n",
                        parsed_seed, c->seed_name);
                fclose(fp); return 0;
            }
        } else if (strcmp(g_tok, "WORD_OPS") == 0) {
            long nops = -1;
            if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &nops) ||
                nops < 0 || nops > MAX_WORD_OPS) {
                fclose(fp); return 0;
            }
            c->n_ops = (size_t)nops;
            for (long i = 0; i < nops; i++) {
                if (!expect_tok(fp, c->ops[i], sizeof(c->ops[i]))) { fclose(fp); return 0; }
            }
        } else {
            fprintf(stderr, "CLAIMS PARSE ERROR: expected WORD_RAW or WORD_OPS, got '%s'\n", g_tok);
            fclose(fp); return 0;
        }

        long has_eq = -1;
        if (!expect_kw(fp, "HAS_EQ") ||
            !expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &has_eq) ||
            (has_eq != 0 && has_eq != 1)) {
            fclose(fp); return 0;
        }
        c->has_eq = (int)has_eq;
        if (c->has_eq) {
            if (!c->is_mahler) {
                dil_init(&c->dil_L); er_init(&c->dil_R);
                if (!expect_kw(fp, "CLAIM_L") || !read_dil_op(fp, &c->dil_L) ||
                    !expect_kw(fp, "CLAIM_R") || !read_er(fp, &c->dil_R)) {
                    fclose(fp); return 0;
                }
            } else {
                mah_init(&c->mah_L, c->mahler_k); rat_init(&c->mah_R);
                if (!expect_kw(fp, "CLAIM_L") || !read_mah_op(fp, &c->mah_L) ||
                    !expect_kw(fp, "CLAIM_R") || !read_rat(fp, &c->mah_R)) {
                    fclose(fp); return 0;
                }
            }
        }
        if (!expect_kw(fp, "END_CLAIM")) { fclose(fp); return 0; }
        ct->len++;
    }
    fclose(fp);
    return 1;
}

/* Check (L1, R1) == lambda * (L2, R2) for some nonzero lambda in Frac(K)
 * by exact cross-multiplication: L1[k]*b0 == L2[k]*a0 and R1*b0 == R2*a0. */
static int dil_eq_up_to_scalar(const DilOp *L1, const ExpRat *R1,
                               const DilOp *L2, const ExpRat *R2) {
    if (L1->len == 0 || L2->len == 0 || L1->len != L2->len) return 0;
    for (size_t i = 0; i < L1->len; i++) {
        if (L1->t[i].d_ord != L2->t[i].d_ord || mpq_cmp(L1->t[i].scale, L2->t[i].scale) != 0)
            return 0;
    }
    const ExpRat *a0 = &L1->t[0].coeff;
    const ExpRat *b0 = &L2->t[0].coeff;
    if (er_is_zero(a0) || er_is_zero(b0)) return 0;

    ExpRat p1, p2;
    er_init(&p1); er_init(&p2);
    int ok = 1;
    for (size_t i = 1; i < L1->len; i++) {
        er_mul(&p1, &L1->t[i].coeff, b0);
        er_mul(&p2, &L2->t[i].coeff, a0);
        if (!er_equal(&p1, &p2)) { ok = 0; break; }
    }
    if (ok) {
        er_mul(&p1, R1, b0);
        er_mul(&p2, R2, a0);
        if (!er_equal(&p1, &p2)) ok = 0;
    }
    er_clear(&p1); er_clear(&p2);
    return ok;
}

static int mah_eq_up_to_scalar(const MahOp *L1, const Rat *R1,
                               const MahOp *L2, const Rat *R2) {
    if (L1->k != L2->k || L1->len == 0 || L2->len == 0 || L1->len != L2->len) return 0;
    for (size_t i = 0; i < L1->len; i++) {
        if (L1->t[i].d_ord != L2->t[i].d_ord || L1->t[i].s_pow != L2->t[i].s_pow) return 0;
    }
    const Rat *a0 = &L1->t[0].coeff;
    const Rat *b0 = &L2->t[0].coeff;
    if (rat_is_zero(a0) || rat_is_zero(b0)) return 0;

    Rat p1, p2;
    rat_init(&p1); rat_init(&p2);
    int ok = 1;
    for (size_t i = 1; i < L1->len; i++) {
        rat_mul(&p1, &L1->t[i].coeff, b0);
        rat_mul(&p2, &L2->t[i].coeff, a0);
        if (!rat_equal(&p1, &p2)) { ok = 0; break; }
    }
    if (ok) {
        rat_mul(&p1, R1, b0);
        rat_mul(&p2, R2, a0);
        if (!rat_equal(&p1, &p2)) ok = 0;
    }
    rat_clear(&p1); rat_clear(&p2);
    return ok;
}

/* Return codes: -1 parse error, 0 FAILED, 1 PROVED_MATCH, 2 PROVED_DIFF, 3 PROVED_NO_EQ */
static int check_dil_cert(FILE *fp, const char *cert_id, const char *seed_name,
                          long num_steps, const Claim *claim, int verbose) {
    DilOp L_cur, L_seed_trust, B, A, Q, L_tilde, L_next, L_final, lhs, rhs;
    ExpRat R_cur, R_seed_trust, R_next, R_final, q_R;
    dil_init(&L_cur); dil_init(&L_seed_trust); dil_init(&B); dil_init(&A); dil_init(&Q);
    dil_init(&L_tilde); dil_init(&L_next); dil_init(&L_final);
    dil_init(&lhs); dil_init(&rhs);
    er_init(&R_cur); er_init(&R_seed_trust); er_init(&R_next); er_init(&R_final); er_init(&q_R);

    DilStepSpec expected[MAX_SUBSTEPS];
    size_t n_exp = 0;
    int has_exp = 0;
    int res = 1; /* 1=ok so far, 0=failed, -1=parse error */

    /* Gap 1: Trusted seed lookup */
    int is_ogf = 0;
    if (!seeds_lookup_dil(seed_name, &L_seed_trust, &R_seed_trust, &is_ogf)) {
        fprintf(stderr, "FAIL [%s]: unknown seed '%s' not in trusted seed table\n", cert_id, seed_name);
        res = 0;
    }

    /* Gap 2: Claim match + C-derived (label, B, A) step sequence */
    if (!claim) {
        fprintf(stderr, "FAIL [%s]: missing claim entry in claims file\n", cert_id);
        res = 0;
    } else if (claim->is_mahler || strcmp(claim->seed_name, seed_name) != 0) {
        fprintf(stderr, "FAIL [%s]: claim mode/seed mismatch (cert='%s', claim='%s')\n",
                cert_id, seed_name, claim->seed_name);
        res = 0;
    } else if (res == 1) {
        if (!steps_expand_dil(is_ogf, claim->ops, claim->n_ops, 0, expected, MAX_SUBSTEPS, &n_exp)) {
            fprintf(stderr, "FAIL [%s]: could not derive trusted step semantics from word\n", cert_id);
            res = 0;
        } else {
            has_exp = 1;
            if ((long)n_exp != num_steps) {
                for (size_t i = 0; i < n_exp; i++) { dil_clear(&expected[i].B); dil_clear(&expected[i].A); }
                has_exp = 0;
                if (steps_expand_dil(is_ogf, claim->ops, claim->n_ops, 1, expected, MAX_SUBSTEPS, &n_exp)) {
                    has_exp = 1;
                }
                if (!has_exp || (long)n_exp != num_steps) {
                    fprintf(stderr, "FAIL [%s]: step count mismatch (cert=%ld, expected=%zu)\n",
                            cert_id, num_steps, n_exp);
                    res = 0;
                }
            }
        }
    }

    if (!expect_kw(fp, "SEED_L") || !read_dil_op(fp, &L_cur) ||
        !expect_kw(fp, "SEED_R") || !read_er(fp, &R_cur)) {
        res = -1;
        goto done;
    }
    if (res == 1) {
        if (dil_is_zero(&L_cur) || !dil_equal(&L_cur, &L_seed_trust) || !er_equal(&R_cur, &R_seed_trust)) {
            fprintf(stderr, "FAIL [%s]: SEED_L/SEED_R do not match trusted seed '%s'\n", cert_id, seed_name);
            res = 0;
        }
    }

    for (long s = 0; s < num_steps; s++) {
        char op_label[256];
        long s_idx = -1;
        if (!expect_kw(fp, "STEP") ||
            !expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &s_idx) || s_idx != s ||
            !expect_tok(fp, op_label, sizeof(op_label)) ||
            !expect_kw(fp, "B") || !read_dil_op(fp, &B) ||
            !expect_kw(fp, "A") || !read_dil_op(fp, &A) ||
            !expect_kw(fp, "Q") || !read_dil_op(fp, &Q) ||
            !expect_kw(fp, "L_TILDE") || !read_dil_op(fp, &L_tilde) ||
            !expect_kw(fp, "L_NEXT") || !read_dil_op(fp, &L_next) ||
            !expect_kw(fp, "R_NEXT") || !read_er(fp, &R_next) ||
            !expect_kw(fp, "END_STEP")) {
            res = -1;
            goto done;
        }
        if (res == 1) {
            if (strcmp(op_label, expected[s].label) != 0) {
                fprintf(stderr, "FAIL [%s] step %ld: op_label '%s' != expected '%s'\n",
                        cert_id, s, op_label, expected[s].label);
                res = 0;
            } else if (!dil_equal(&B, &expected[s].B)) {
                fprintf(stderr, "FAIL [%s] step %ld (%s): B does not match C-derived step semantics\n",
                        cert_id, s, op_label);
                res = 0;
            } else if (!dil_equal(&A, &expected[s].A)) {
                fprintf(stderr, "FAIL [%s] step %ld (%s): A does not match C-derived step semantics\n",
                        cert_id, s, op_label);
                res = 0;
            } else if (dil_is_zero(&B) || dil_is_zero(&A) || dil_is_zero(&Q) ||
                       dil_is_zero(&L_tilde) || dil_is_zero(&L_next)) {
                fprintf(stderr, "FAIL [%s] step %ld (%s): zero operator in certificate\n",
                        cert_id, s, op_label);
                res = 0;
            } else {
                dil_compose(&lhs, &Q, &L_cur);
                dil_compose(&rhs, &L_tilde, &B);
                if (!dil_equal(&lhs, &rhs)) {
                    fprintf(stderr, "FAIL [%s] step %ld (%s): Q * L_cur != L_tilde * B\n",
                            cert_id, s, op_label);
                    res = 0;
                }
                dil_compose(&rhs, &L_tilde, &A);
                if (!dil_equal(&L_next, &rhs)) {
                    fprintf(stderr, "FAIL [%s] step %ld (%s): L_next != L_tilde * A\n",
                            cert_id, s, op_label);
                    res = 0;
                }
                dil_apply_er(&q_R, &Q, &R_cur);
                if (!er_equal(&R_next, &q_R)) {
                    fprintf(stderr, "FAIL [%s] step %ld (%s): R_next != Q(R_cur)\n",
                            cert_id, s, op_label);
                    res = 0;
                }
            }
        }
        dil_set(&L_cur, &L_next);
        er_set(&R_cur, &R_next);
    }

    if (!expect_kw(fp, "FINAL_L") || !read_dil_op(fp, &L_final) ||
        !expect_kw(fp, "FINAL_R") || !read_er(fp, &R_final) ||
        !expect_kw(fp, "END_CERT")) {
        res = -1;
        goto done;
    }

    if (res == 1) {
        if (dil_is_zero(&L_final) || !dil_equal(&L_cur, &L_final) || !er_equal(&R_cur, &R_final)) {
            fprintf(stderr, "FAIL [%s]: final (L, R) mismatch\n", cert_id);
            res = 0;
        } else if (claim->has_eq) {
            if (dil_eq_up_to_scalar(&L_final, &R_final, &claim->dil_L, &claim->dil_R)) {
                res = 1; /* PROVED_MATCH */
                if (verbose) printf("PROVED_MATCH  DILATION  %-48s steps=%ld\n", cert_id, num_steps);
            } else {
                res = 2; /* PROVED_DIFF */
                if (verbose) printf("PROVED_DIFF   DILATION  %-48s steps=%ld\n", cert_id, num_steps);
            }
        } else {
            res = 3; /* PROVED_NO_EQ */
            if (verbose) printf("PROVED_WORD   DILATION  %-48s steps=%ld\n", cert_id, num_steps);
        }
    }

done:
    if (has_exp) {
        for (size_t i = 0; i < n_exp; i++) {
            dil_clear(&expected[i].B);
            dil_clear(&expected[i].A);
        }
    }
    dil_clear(&L_cur); dil_clear(&L_seed_trust); dil_clear(&B); dil_clear(&A); dil_clear(&Q);
    dil_clear(&L_tilde); dil_clear(&L_next); dil_clear(&L_final);
    dil_clear(&lhs); dil_clear(&rhs);
    er_clear(&R_cur); er_clear(&R_seed_trust); er_clear(&R_next); er_clear(&R_final); er_clear(&q_R);
    return res;
}

static int check_mah_cert(FILE *fp, const char *cert_id, unsigned long k, const char *seed_name,
                          long num_steps, const Claim *claim, int verbose) {
    MahOp L_cur, L_seed_trust, B, A, Q, L_tilde, L_next, L_final, lhs, rhs;
    Rat R_cur, R_seed_trust, R_next, R_final, q_R;
    mah_init(&L_cur, k); mah_init(&L_seed_trust, k); mah_init(&B, k); mah_init(&A, k); mah_init(&Q, k);
    mah_init(&L_tilde, k); mah_init(&L_next, k); mah_init(&L_final, k);
    mah_init(&lhs, k); mah_init(&rhs, k);
    rat_init(&R_cur); rat_init(&R_seed_trust); rat_init(&R_next); rat_init(&R_final); rat_init(&q_R);

    MahStepSpec expected[MAX_SUBSTEPS];
    size_t n_exp = 0;
    int has_exp = 0;
    int res = 1;

    if (!seeds_lookup_mah(seed_name, k, &L_seed_trust, &R_seed_trust)) {
        fprintf(stderr, "FAIL [%s]: unknown MAHLER(%lu) seed '%s'\n", cert_id, k, seed_name);
        res = 0;
    }

    if (!claim) {
        fprintf(stderr, "FAIL [%s]: missing claim entry\n", cert_id);
        res = 0;
    } else if (!claim->is_mahler || claim->mahler_k != k || strcmp(claim->seed_name, seed_name) != 0) {
        fprintf(stderr, "FAIL [%s]: claim mode/seed mismatch\n", cert_id);
        res = 0;
    } else if (res == 1) {
        if (!steps_expand_mah(k, claim->ops, claim->n_ops, expected, MAX_SUBSTEPS, &n_exp)) {
            fprintf(stderr, "FAIL [%s]: could not derive MAHLER step semantics\n", cert_id);
            res = 0;
        } else {
            has_exp = 1;
            if ((long)n_exp != num_steps) {
                fprintf(stderr, "FAIL [%s]: step count mismatch (cert=%ld, expected=%zu)\n",
                        cert_id, num_steps, n_exp);
                res = 0;
            }
        }
    }

    if (!expect_kw(fp, "SEED_L") || !read_mah_op(fp, &L_cur) ||
        !expect_kw(fp, "SEED_R") || !read_rat(fp, &R_cur)) {
        res = -1;
        goto done;
    }
    if (res == 1) {
        if (mah_is_zero(&L_cur) || !mah_equal(&L_cur, &L_seed_trust) || !rat_equal(&R_cur, &R_seed_trust)) {
            fprintf(stderr, "FAIL [%s]: SEED_L/SEED_R do not match trusted MAHLER seed '%s'\n", cert_id, seed_name);
            res = 0;
        }
    }

    for (long s = 0; s < num_steps; s++) {
        char op_label[256];
        long s_idx = -1;
        if (!expect_kw(fp, "STEP") ||
            !expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &s_idx) || s_idx != s ||
            !expect_tok(fp, op_label, sizeof(op_label)) ||
            !expect_kw(fp, "B") || !read_mah_op(fp, &B) ||
            !expect_kw(fp, "A") || !read_mah_op(fp, &A) ||
            !expect_kw(fp, "Q") || !read_mah_op(fp, &Q) ||
            !expect_kw(fp, "L_TILDE") || !read_mah_op(fp, &L_tilde) ||
            !expect_kw(fp, "L_NEXT") || !read_mah_op(fp, &L_next) ||
            !expect_kw(fp, "R_NEXT") || !read_rat(fp, &R_next) ||
            !expect_kw(fp, "END_STEP")) {
            res = -1;
            goto done;
        }
        if (res == 1) {
            if (strcmp(op_label, expected[s].label) != 0) {
                fprintf(stderr, "FAIL [%s] step %ld: op_label '%s' != expected '%s'\n",
                        cert_id, s, op_label, expected[s].label);
                res = 0;
            } else if (!mah_equal(&B, &expected[s].B)) {
                fprintf(stderr, "FAIL [%s] step %ld (%s): B does not match C-derived MAHLER semantics\n",
                        cert_id, s, op_label);
                res = 0;
            } else if (!mah_equal(&A, &expected[s].A)) {
                fprintf(stderr, "FAIL [%s] step %ld (%s): A does not match C-derived MAHLER semantics\n",
                        cert_id, s, op_label);
                res = 0;
            } else if (mah_is_zero(&B) || mah_is_zero(&A) || mah_is_zero(&Q) ||
                       mah_is_zero(&L_tilde) || mah_is_zero(&L_next)) {
                fprintf(stderr, "FAIL [%s] step %ld (%s): zero operator in certificate\n",
                        cert_id, s, op_label);
                res = 0;
            } else {
                mah_compose(&lhs, &Q, &L_cur);
                mah_compose(&rhs, &L_tilde, &B);
                if (!mah_equal(&lhs, &rhs)) {
                    fprintf(stderr, "FAIL [%s] step %ld (%s): Q * L_cur != L_tilde * B\n",
                            cert_id, s, op_label);
                    res = 0;
                }
                mah_compose(&rhs, &L_tilde, &A);
                if (!mah_equal(&L_next, &rhs)) {
                    fprintf(stderr, "FAIL [%s] step %ld (%s): L_next != L_tilde * A\n",
                            cert_id, s, op_label);
                    res = 0;
                }
                mah_apply_rat(&q_R, &Q, &R_cur);
                if (!rat_equal(&R_next, &q_R)) {
                    fprintf(stderr, "FAIL [%s] step %ld (%s): R_next != Q(R_cur)\n",
                            cert_id, s, op_label);
                    res = 0;
                }
            }
        }
        mah_set(&L_cur, &L_next);
        rat_set(&R_cur, &R_next);
    }

    if (!expect_kw(fp, "FINAL_L") || !read_mah_op(fp, &L_final) ||
        !expect_kw(fp, "FINAL_R") || !read_rat(fp, &R_final) ||
        !expect_kw(fp, "END_CERT")) {
        res = -1;
        goto done;
    }

    if (res == 1) {
        if (mah_is_zero(&L_final) || !mah_equal(&L_cur, &L_final) || !rat_equal(&R_cur, &R_final)) {
            fprintf(stderr, "FAIL [%s]: final (L, R) mismatch\n", cert_id);
            res = 0;
        } else if (claim->has_eq) {
            if (mah_eq_up_to_scalar(&L_final, &R_final, &claim->mah_L, &claim->mah_R)) {
                res = 1;
                if (verbose) printf("PROVED_MATCH  MAHLER(%lu) %-46s steps=%ld\n", k, cert_id, num_steps);
            } else {
                res = 2;
                if (verbose) printf("PROVED_DIFF   MAHLER(%lu) %-46s steps=%ld\n", k, cert_id, num_steps);
            }
        } else {
            res = 3;
            if (verbose) printf("PROVED_WORD   MAHLER(%lu) %-46s steps=%ld\n", k, cert_id, num_steps);
        }
    }

done:
    if (has_exp) {
        for (size_t i = 0; i < n_exp; i++) {
            mah_clear(&expected[i].B);
            mah_clear(&expected[i].A);
        }
    }
    mah_clear(&L_cur); mah_clear(&L_seed_trust); mah_clear(&B); mah_clear(&A); mah_clear(&Q);
    mah_clear(&L_tilde); mah_clear(&L_next); mah_clear(&L_final);
    mah_clear(&lhs); mah_clear(&rhs);
    rat_clear(&R_cur); rat_clear(&R_seed_trust); rat_clear(&R_next); rat_clear(&R_final); rat_clear(&q_R);
    return res;
}

int main(int argc, char **argv) {
    int verbose = 0;
    int require_match = 0;
    int argi = 1;
    while (argi < argc) {
        if (strcmp(argv[argi], "-v") == 0) { verbose = 1; argi++; }
        else if (strcmp(argv[argi], "--require-claim-match") == 0) { require_match = 1; argi++; }
        else break;
    }
    int rem = argc - argi;
    if (rem <= 0 || (rem % 2) != 0) {
        fprintf(stderr, "Usage: %s [-v] [--require-claim-match] <cert1> <claims1> [<cert2> <claims2> ...]\n", argv[0]);
        return 2;
    }

    long tot_total = 0, tot_match = 0, tot_diff = 0, tot_noeq = 0, tot_fail = 0;

    for (int p = argi; p < argc; p += 2) {
        const char *cert_path = argv[p];
        const char *claim_path = argv[p + 1];

        ClaimTable ct;
        ct_init(&ct);
        if (!ct_load(&ct, claim_path)) {
            ct_clear(&ct);
            return 2;
        }

        FILE *fp = fopen(cert_path, "r");
        if (!fp) {
            fprintf(stderr, "ERROR: cannot open '%s'\n", cert_path);
            ct_clear(&ct);
            return 2;
        }

        long f_total = 0, f_match = 0, f_diff = 0, f_noeq = 0, f_fail = 0;
        for (;;) {
            int r = next_tok(fp, g_tok, sizeof(g_tok));
            if (r < 0) { fclose(fp); ct_clear(&ct); return 2; }
            if (r == 0) break;
            if (strcmp(g_tok, "CERT") != 0) {
                fprintf(stderr, "PARSE ERROR in %s: expected CERT, got '%s'\n", cert_path, g_tok);
                fclose(fp); ct_clear(&ct); return 2;
            }
            char cert_id[512], mode[32], seed_name[128];
            long num_steps = -1;
            if (!expect_tok(fp, cert_id, sizeof(cert_id)) ||
                !expect_tok(fp, mode, sizeof(mode))) {
                fclose(fp); ct_clear(&ct); return 2;
            }
            const Claim *claim = ct_find(&ct, cert_id);
            int res = -1;
            if (strcmp(mode, "DILATION") == 0) {
                if (!expect_tok(fp, seed_name, sizeof(seed_name)) ||
                    !expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &num_steps) || num_steps < 0) {
                    fclose(fp); ct_clear(&ct); return 2;
                }
                res = check_dil_cert(fp, cert_id, seed_name, num_steps, claim, verbose);
            } else if (strcmp(mode, "MAHLER") == 0) {
                long k = -1;
                if (!expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &k) || k < 2 ||
                    !expect_tok(fp, seed_name, sizeof(seed_name)) ||
                    !expect_tok(fp, g_tok, sizeof(g_tok)) || !parse_long(g_tok, &num_steps) || num_steps < 0) {
                    fclose(fp); ct_clear(&ct); return 2;
                }
                res = check_mah_cert(fp, cert_id, (unsigned long)k, seed_name, num_steps, claim, verbose);
            } else {
                fprintf(stderr, "PARSE ERROR: unknown mode '%s'\n", mode);
                fclose(fp); ct_clear(&ct); return 2;
            }
            if (res < 0) { fclose(fp); ct_clear(&ct); return 2; }

            f_total++; tot_total++;
            if (res == 1) { f_match++; tot_match++; }
            else if (res == 2) {
                f_diff++; tot_diff++;
                if (require_match) {
                    fprintf(stderr, "FAIL [%s]: proved equation differs from stored claim (--require-claim-match)\n", cert_id);
                    f_fail++; tot_fail++;
                }
            }
            else if (res == 3) { f_noeq++; tot_noeq++; }
            else { f_fail++; tot_fail++; }
        }
        fclose(fp);
        ct_clear(&ct);
        printf("FILE %-30s total=%-4ld | MATCH=%-4ld DIFF=%-4ld WORD_ONLY=%-4ld | FAILED=%ld\n",
               cert_path, f_total, f_match, f_diff, f_noeq, f_fail);
    }

    printf("TOTAL: %ld checked | MATCH=%ld DIFF=%ld WORD_ONLY=%ld | FAILED=%ld\n",
           tot_total, tot_match, tot_diff, tot_noeq, tot_fail);
    return (tot_fail == 0 && tot_total > 0) ? 0 : 1;
}
