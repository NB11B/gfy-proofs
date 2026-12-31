/* Stage 6h search: mutually coupled / adaptive-step two-variable rational rules.
   Screening in long double. Output: per-family counts, hits, near misses.
   Compile: gcc -O2 -o search6h search6h.c -lm
*/
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>

typedef long double ld;

/* ---------- polynomial in (a,b,x), degree <= 2, monomials: 1,a,b,x,a^2,ab,ax,b^2,bx,x^2 ---------- */
#define NM 10
static const int MA[NM] = {0,1,0,0,2,1,1,0,0,0};
static const int MB[NM] = {0,0,1,0,0,1,0,2,1,0};
static const int MX[NM] = {0,0,0,1,0,0,1,0,1,2};

typedef struct { int c[NM]; } Poly;

static ld peval(const Poly *p, ld a, ld b, ld x) {
    ld s = 0;
    for (int i = 0; i < NM; i++) if (p->c[i]) {
        ld t = p->c[i];
        for (int k = 0; k < MA[i]; k++) t *= a;
        for (int k = 0; k < MB[i]; k++) t *= b;
        for (int k = 0; k < MX[i]; k++) t *= x;
        s += t;
    }
    return s;
}

/* rule types for a-update */
enum { R_MULT_B, R_MULT_AB, R_AFF_B, R_AFF_AB, R_MOB_B, R_MOB_AB, R_NLIN_AB, R_ADAPT };
/* b-update types */
enum { B_HARM, B_HALF, B_COUNT, B_COUPLED, B_ADAPT };

typedef struct {
    int rtype, btype;
    Poly P, Q;       /* a' = a*P/Q, or affine a' = a*P/Q + ..., see below */
    Poly P2, Q2;     /* second part for affine/mobius */
    Poly U, V;       /* b' = U/V */
    int adapt;       /* adaptive scheme id */
    ld a0, b0; int b0isx;
} Rule;

static int bad;

static void step(const Rule *R, ld a, ld b, ld x, ld *na, ld *nb) {
    ld p, q;
    switch (R->rtype) {
    case R_MULT_B: case R_MULT_AB:
        p = peval(&R->P, a, b, x); q = peval(&R->Q, a, b, x);
        if (q == 0) { bad = 1; return; }
        *na = a * p / q; break;
    case R_AFF_B: case R_AFF_AB:
        p = peval(&R->P, a, b, x); q = peval(&R->Q, a, b, x);
        if (q == 0) { bad = 1; return; }
        { ld p2 = peval(&R->P2, a, b, x), q2 = peval(&R->Q2, a, b, x);
          if (q2 == 0) { bad = 1; return; }
          *na = a * p / q + p2 / q2; }
        break;
    case R_MOB_B: case R_MOB_AB: {
        /* a' = (A a + B)/(C a + D); A=P, B=P2, C=Q, D=Q2 */
        ld A = peval(&R->P, a, b, x), B = peval(&R->P2, a, b, x);
        ld C = peval(&R->Q, a, b, x), D = peval(&R->Q2, a, b, x);
        ld den = C * a + D;
        if (den == 0) { bad = 1; return; }
        *na = (A * a + B) / den; }
        break;
    case R_NLIN_AB:
        p = peval(&R->P, a, b, x); q = peval(&R->Q, a, b, x);
        if (q == 0) { bad = 1; return; }
        *na = p / q; break;
    case R_ADAPT: {
        ld h = x * b;
        switch (R->adapt) {
        case 0: *na = a * (1 + h); break;                        /* Euler */
        case 1: if (1 - h/2 == 0) { bad = 1; return; } *na = a * (1 + h/2) / (1 - h/2); break; /* trapezoid */
        case 2: *na = a * (1 + h + h*h/2); break;                /* Heun/midpoint for y'=y */
        case 3: if (1 - h + h*h/2 == 0) { bad = 1; return; } *na = a * (1 + h*h/2) / (1 - h + h*h/2); break; /* Pade [1/2]? */
        case 4: { ld d = 1 - h/2 + h*h/12; if (d == 0) { bad = 1; return; } *na = a * (1 + h/2 + h*h/12) / d; } break; /* Pade [2/2] */
        }
        break; }
    }
    switch (R->btype) {
    case B_HARM: if (1 + b == 0) { bad = 1; return; } *nb = b / (1 + b); break;
    case B_HALF: *nb = b / 2; break;
    case B_COUNT: *nb = b + 1; break;
    case B_COUPLED: case B_ADAPT: {
        ld u = peval(&R->U, a, b, x), v = peval(&R->V, a, b, x);
        if (v == 0) { bad = 1; return; }
        *nb = u / v; }
        break;
    }
    if (!isfinite(*na) || !isfinite(*nb) || fabsl(*na) > 1e30L || fabsl(*nb) > 1e30L) bad = 1;
}

/* run n steps; returns a_n; sets *ok */
static ld run(const Rule *R, ld x, int n, int *ok) {
    ld a = R->a0, b = R->b0isx ? x : R->b0;
    bad = 0;
    for (int i = 0; i < n; i++) {
        ld na, nb;
        step(R, a, b, x, &na, &nb);
        if (bad) { *ok = 0; return 0; }
        a = na; b = nb;
        if (i % 64 == 63) {
            if (fabsl(a) > 1e6L || (fabsl(a) < 1e-6L && i > 500)) { *ok = 0; return 0; }
        }
    }
    *ok = 1;
    return a;
}

static const ld XS[4] = {1.0L, 0.5L, 2.0L, -0.5L};

typedef struct { long tested, defined, conv, hits, near, powers; } Stats;

static char desc[512];
static long basehist[8]; /* 0: c=1, 1: |c-1|<1e-3, 2: other */
static long conv_nonpower;

/* classify: returns nothing, prints interesting */
static void classify(const Rule *R, Stats *S, const char *fam, const char *d) {
    S->tested++;
    if (S->tested % 200000 == 0) { fprintf(stderr, "progress %s %ld\n", fam, S->tested); }
    ld a1[4], a2[4], a3[4];
    int ok;
    for (int i = 0; i < 4; i++) {
        a1[i] = run(R, XS[i], 250, &ok); if (!ok) return;
        a2[i] = run(R, XS[i], 1000, &ok); if (!ok) return;
        a3[i] = run(R, XS[i], 4000, &ok); if (!ok) return;
    }
    S->defined++;
    /* Richardson (assuming error ~ K/n): L = (4 a_4000 - a_1000)/3 */
    ld L[4];
    for (int i = 0; i < 4; i++) {
        ld d32 = fabsl(a3[i] - a2[i]), d21 = fabsl(a2[i] - a1[i]);
        ld s = fabsl(a3[i]) + 1;
        if (d32 > 1e-2L * s) return;                  /* not settled */
        if (!(d32 <= 0.6L * d21 || d32 <= 1e-12L * s)) return; /* differences must shrink */
        L[i] = (4 * a3[i] - a2[i]) / 3;
    }
    S->conv++;
    ld maxrel = 0, maxrel_raw = 0; int improving = 1;
    for (int i = 0; i < 4; i++) {
        ld e = expl(XS[i]);
        ld r = fabsl(L[i] - e) / e;
        ld r3 = fabsl(a3[i] - e) / e, r2 = fabsl(a2[i] - e) / e;
        if (r > maxrel) maxrel = r;
        if (r3 > maxrel_raw) maxrel_raw = r3;
        if (!(r3 < r2 || r3 < 1e-15L)) improving = 0;
    }
    if (maxrel < 1e-6L && improving) {
        S->hits++;
        printf("HIT %s %s maxrel=%.3Le\n", fam, d, maxrel);
    }
    /* power check on extrapolated limits: log(L)/x constant across x */
    ld cs[4]; int ispow = 1;
    for (int i = 0; i < 4; i++) {
        if (L[i] <= 0) { ispow = 0; break; }
        cs[i] = logl(L[i]) / XS[i];
    }
    ld c0 = cs[0];
    if (ispow) for (int i = 1; i < 4; i++) if (fabsl(cs[i] - c0) > 1e-5L) ispow = 0;
    if (ispow) {
        ld c = expl(c0);
        if (fabsl(c - 1) < 1e-9L) basehist[0]++; else if (fabsl(c - 1) < 1e-3L) basehist[1]++; else basehist[2]++;
        if (fabsl(c0 - 1) < 1e-5L) {
            printf("POWER-E %s %s |c-e|<%.1Le\n", fam, d, fabsl(c - expl(1.0L)));
        } else if (fabsl(c - expl(1.0L)) < 0.6L) {
            S->near++;
            printf("NEAR %s %s c=%.15Le vals:", fam, d, c);
            for (int i = 0; i < 4; i++) printf(" %.12Le", L[i]);
            printf("\n");
        } else {
            S->powers++;
            if (S->powers <= 400) {
                printf("POWER %s %s c=%.12Le\n", fam, d, c);
            }
        }
    } else { conv_nonpower++; if (maxrel < 1e-3L) {
        printf("CLOSE-NONPOWER %s %s vals:", fam, d);
        for (int i = 0; i < 4; i++) printf(" %.12Le", L[i]);
        printf("\n");
    } }
}

/* ---------- enumeration helpers ---------- */
/* generate all polynomials with coefficients in -C..C supported on a monomial subset, with bounded count */
typedef struct { Poly list[20000]; int n; } PolyList;

static void gen_polys(PolyList *L, const int *mons, int nm, int C, int maxterms) {
    int rng = 2 * C + 1;
    long total = 1;
    for (int i = 0; i < nm; i++) total *= rng;
    L->n = 0;
    for (long code = 0; code < total; code++) {
        long t = code; Poly p; memset(&p, 0, sizeof p); int terms = 0;
        for (int i = 0; i < nm; i++) { int d = t % rng; t /= rng; p.c[mons[i]] = d - C; if (d - C) terms++; }
        if (terms == 0 || terms > maxterms) continue;
        L->list[L->n++] = p;
    }
}

static void poly_str(const Poly *p, char *out) {
    static const char *nm[NM] = {"1","a","b","x","a^2","a*b","a*x","b^2","b*x","x^2"};
    out[0] = 0; int first = 1;
    for (int i = 0; i < NM; i++) if (p->c[i]) {
        char buf[64]; sprintf(buf, "%s%d*%s", first ? "" : "+", p->c[i], nm[i]); strcat(out, buf); first = 0;
    }
    if (first) strcpy(out, "0");
}

int main(int argc, char **argv) {
    int which = argc > 1 ? atoi(argv[1]) : 0;
    if (which == 0) {
        Stats T; memset(&T, 0, sizeof T);
        Rule R; memset(&R, 0, sizeof R);
        /* 6e doubling product: P = (2b-1+x)(2b+x) = 4b^2 + 4bx - 2b + x^2 - x ; Q = 2(b+x)(2b-1) = 4b^2 + 4bx - 2b - 2x */
        R.rtype = R_MULT_B; R.btype = B_COUNT; R.a0 = 1; R.b0 = 1;
        R.P.c[7] = 4; R.P.c[8] = 4; R.P.c[2] = -2; R.P.c[9] = 1; R.P.c[3] = -1;
        R.Q.c[7] = 4; R.Q.c[8] = 4; R.Q.c[2] = -2; R.Q.c[3] = -2;
        { int ok; for (int i = 0; i < 4; i++) for (int n = 250; n <= 4000; n *= 4) { ld v = run(&R, XS[i], n, &ok); printf("dbg x=%d n=%d ok=%d a=%.10Le\n", i, n, ok, v); } }
        classify(&R, &T, "VALID", "6e doubling product -> 2^x");
        printf("validation 2^x: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n", T.tested, T.defined, T.conv, T.hits, T.near, T.powers);
        /* Euler with harmonic clock and step x*b? not e^x. Instead direct Euler needs n known. */
        memset(&T, 0, sizeof T); memset(&R, 0, sizeof R);
        R.rtype = R_ADAPT; R.adapt = 0; R.btype = B_HARM; R.a0 = 1; R.b0 = 1;
        classify(&R, &T, "VALID", "Euler h=x*b harmonic");
        printf("validation euler-harmonic: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n", T.tested, T.defined, T.conv, T.hits, T.near, T.powers);
        return 0;
    }
    if (which == 99) {
        int mons_bx[6] = {0,2,3,7,8,9}; int mons_small[7] = {0,1,2,3,5,6,8}; int mons_lin[4] = {0,1,2,3}; int mons_q[7] = {0,1,2,3,4,5,7};
        PolyList L1, L2, L3, L4; gen_polys(&L1, mons_bx, 6, 2, 3); gen_polys(&L2, mons_small, 7, 1, 3); gen_polys(&L3, mons_lin, 4, 2, 3); gen_polys(&L4, mons_lin, 4, 1, 2);
        PolyList L5; gen_polys(&L5, mons_q, 7, 1, 2);
        printf("bx C2: %d, small C1: %d, lin C2: %d, lin C1: %d, quad C1: %d\n", L1.n, L2.n, L3.n, L4.n, L5.n);
        return 0;
    }
    Stats S; memset(&S, 0, sizeof S);
    char s1[128], s2[128], s3[128], s4[128];

    /* monomial index: 0:1 1:a 2:b 3:x 4:a^2 5:ab 6:ax 7:b^2 8:bx 9:x^2 */
    int mons_bx[6] = {0,2,3,7,8,9};      /* polynomials in b,x degree<=2 */
    int mons_abx[10] = {0,1,2,3,4,5,6,7,8,9};

    if (which == 1) {
        /* Family A: autonomous shrinking/doubling/counter clocks, a' = a*P(b,x)/Q(b,x) */
        PolyList LP, LQ; gen_polys(&LP, mons_bx, 6, 2, 3); gen_polys(&LQ, mons_bx, 6, 2, 3);
        int bts[3] = {B_HARM, B_HALF, B_COUNT};
        const char *bn[3] = {"b'=b/(1+b)", "b'=b/2", "b'=b+1"};
        for (int t = 0; t < 3; t++) {
            Stats T; memset(&T, 0, sizeof T);
            for (int i = 0; i < LP.n; i++) for (int j = 0; j < LQ.n; j++) for (int b0x = 0; b0x < 2; b0x++) {
                Rule R; memset(&R, 0, sizeof R);
                R.rtype = R_MULT_B; R.btype = bts[t]; R.P = LP.list[i]; R.Q = LQ.list[j];
                R.a0 = 1; R.b0 = 1; R.b0isx = b0x;
                poly_str(&R.P, s1); poly_str(&R.Q, s2);
                snprintf(desc, sizeof desc, "%s a'=a*(%s)/(%s) a0=1 b0=%s", bn[t], s1, s2, b0x ? "x" : "1");
                classify(&R, &T, "A", desc);
            }
            printf("FAMILY A [%s, mult, P,Q in b,x deg<=2, coeff -2..2, <=3 terms]: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n",
                   bn[t], T.tested, T.defined, T.conv, T.hits, T.near, T.powers);
        }
    }
    if (which == 2) {
        /* Family B: a-dependent multiplier a' = a*P(a,b,x)/Q(a,b,x), autonomous clocks */
        int mons_small[7] = {0,1,2,3,5,6,8};  /* 1,a,b,x,ab,ax,bx */
        PolyList LP, LQ; gen_polys(&LP, mons_small, 7, 1, 3); gen_polys(&LQ, mons_small, 7, 1, 3);
        int bts[3] = {B_HARM, B_HALF, B_COUNT};
        const char *bn[3] = {"b'=b/(1+b)", "b'=b/2", "b'=b+1"};
        for (int t = 0; t < 3; t++) {
            Stats T; memset(&T, 0, sizeof T);
            for (int i = 0; i < LP.n; i++) for (int j = 0; j < LQ.n; j++) {
                Rule R; memset(&R, 0, sizeof R);
                R.rtype = R_MULT_AB; R.btype = bts[t]; R.P = LP.list[i]; R.Q = LQ.list[j];
                R.a0 = 1; R.b0 = 1; R.b0isx = 0;
                poly_str(&R.P, s1); poly_str(&R.Q, s2);
                snprintf(desc, sizeof desc, "%s a'=a*(%s)/(%s) a0=1 b0=1", bn[t], s1, s2);
                classify(&R, &T, "B", desc);
            }
            printf("FAMILY B [%s, a'=a*P/Q with P,Q in a,b,x coeff -1..1, <=3 terms]: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n",
                   bn[t], T.tested, T.defined, T.conv, T.hits, T.near, T.powers);
        }
    }
    if (which == 3) {
        /* Family C: mutually coupled, b' = U(a,b,x)/V(a,b,x) depending on a; a' = a*P/Q (P,Q may depend on a) */
        int mons_lin[4] = {0,1,2,3};  /* linear 1,a,b,x */
        PolyList LU, LP; gen_polys(&LU, mons_lin, 4, 1, 3); gen_polys(&LP, mons_lin, 4, 1, 2);
        Stats T; memset(&T, 0, sizeof T);
        for (int iu = 0; iu < LU.n; iu++) for (int iv = 0; iv < LU.n; iv++)
        for (int ip = 0; ip < LP.n; ip++) for (int iq = 0; iq < LP.n; iq++) {
            /* require b' depends on a */
            if (LU.list[iu].c[1] == 0 && LU.list[iv].c[1] == 0) continue;
            Rule R; memset(&R, 0, sizeof R);
            R.rtype = R_MULT_AB; R.btype = B_COUPLED; R.P = LP.list[ip]; R.Q = LP.list[iq];
            R.U = LU.list[iu]; R.V = LU.list[iv];
            R.a0 = 1; R.b0 = 1;
            poly_str(&R.P, s1); poly_str(&R.Q, s2); poly_str(&R.U, s3); poly_str(&R.V, s4);
            snprintf(desc, sizeof desc, "a'=a*(%s)/(%s) b'=(%s)/(%s) (1,1)", s1, s2, s3, s4);
            classify(&R, &T, "C", desc);
        }
        printf("FAMILY C [coupled b'=U/V linear in a,b,x coeff -1..1 depending on a; a'=a*P/Q linear coeff -1..1]: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n",
               T.tested, T.defined, T.conv, T.hits, T.near, T.powers);
    }
    if (which == 4) {
        /* Family D: adaptive step h = x*b, schemes Euler/trapezoid/Heun/Pade, b' rational in (a,b) */
        int mons_lin[4] = {0,1,2,3};
        PolyList LU; gen_polys(&LU, mons_lin, 4, 2, 3);
        /* plus structured clocks */
        Stats T; memset(&T, 0, sizeof T);
        for (int ad = 0; ad < 5; ad++) {
            Stats TA; memset(&TA, 0, sizeof TA);
            for (int iu = 0; iu < LU.n; iu++) for (int iv = 0; iv < LU.n; iv++) for (int b0x = 0; b0x < 2; b0x++) {
                Rule R; memset(&R, 0, sizeof R);
                R.rtype = R_ADAPT; R.adapt = ad; R.btype = B_ADAPT; R.U = LU.list[iu]; R.V = LU.list[iv];
                R.a0 = 1; R.b0 = 1; R.b0isx = b0x;
                poly_str(&R.U, s3); poly_str(&R.V, s4);
                snprintf(desc, sizeof desc, "scheme=%d h=x*b b'=(%s)/(%s) b0=%s", ad, s3, s4, b0x ? "x" : "1");
                classify(&R, &TA, "D", desc);
            }
            for (int cl = 0; cl < 3; cl++) for (int b0x = 0; b0x < 2; b0x++) {
                Rule R; memset(&R, 0, sizeof R);
                R.rtype = R_ADAPT; R.adapt = ad; R.btype = cl == 0 ? B_HARM : (cl == 1 ? B_HALF : B_COUNT);
                R.a0 = 1; R.b0 = 1; R.b0isx = b0x;
                snprintf(desc, sizeof desc, "scheme=%d h=x*b clock=%d b0=%s", ad, cl, b0x ? "x" : "1");
                classify(&R, &TA, "D", desc);
            }
            printf("FAMILY D [scheme %d]: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n", ad, TA.tested, TA.defined, TA.conv, TA.hits, TA.near, TA.powers);
            T.tested += TA.tested; T.defined += TA.defined; T.conv += TA.conv; T.hits += TA.hits; T.near += TA.near;
        }
        printf("FAMILY D total: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n", T.tested, T.defined, T.conv, T.hits, T.near, T.powers);
    }
    if (which == 5) {
        /* Family E: affine and Mobius a-updates with coupled b' */
        int mons_lin[4] = {0,1,2,3};
        PolyList LP; gen_polys(&LP, mons_lin, 4, 1, 2);
        PolyList LU; gen_polys(&LU, mons_lin, 4, 1, 2);
        PolyList LP1; gen_polys(&LP1, mons_lin, 4, 1, 1);
        for (int kind = 0; kind < 2; kind++) {
            Stats T; memset(&T, 0, sizeof T);
            for (int iu = 0; iu < LU.n; iu++) for (int iv = 0; iv < LU.n; iv++) {
                if (LU.list[iu].c[1] == 0 && LU.list[iv].c[1] == 0) continue;
                for (int i1 = 0; i1 < LP1.n; i1++) for (int i2 = 0; i2 < LP1.n; i2++)
                for (int i3 = 0; i3 < LP1.n; i3++) for (int i4 = 0; i4 < LP1.n; i4++) {
                    Rule R; memset(&R, 0, sizeof R);
                    R.rtype = kind == 0 ? R_AFF_AB : R_MOB_AB; R.btype = B_COUPLED;
                    R.P = LP1.list[i1]; R.Q = LP1.list[i2]; R.P2 = LP1.list[i3]; R.Q2 = LP1.list[i4];
                    R.U = LU.list[iu]; R.V = LU.list[iv];
                    R.a0 = 1; R.b0 = 1;
                    poly_str(&R.P, s1); poly_str(&R.Q, s2); poly_str(&R.P2, s3); poly_str(&R.Q2, s4);
                    char s5[128], s6[128]; poly_str(&R.U, s5); poly_str(&R.V, s6);
                    if (kind == 0) snprintf(desc, sizeof desc, "a'=a*(%s)/(%s)+(%s)/(%s) b'=(%s)/(%s)", s1, s2, s3, s4, s5, s6);
                    else snprintf(desc, sizeof desc, "a'=((%s)*a+(%s))/((%s)*a+(%s)) b'=(%s)/(%s)", s1, s3, s2, s4, s5, s6);
                    classify(&R, &T, kind == 0 ? "E-aff" : "E-mob", desc);
                }
            }
            printf("FAMILY E [%s, coupled linear b']: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n",
                   kind == 0 ? "affine, each coefficient polynomial a single monomial" : "mobius, each coefficient polynomial a single monomial", T.tested, T.defined, T.conv, T.hits, T.near, T.powers);
        }
    }
    if (which == 6) {
        /* Family F: nonlinear a' = P(a,b,x)/Q(a,b,x) (general rational, degree<=2) with coupled b' linear */
        int mons_q[7] = {0,1,2,3,4,5,7};
        PolyList LP; gen_polys(&LP, mons_q, 7, 1, 2);
        int mons_lin[4] = {0,1,2,3};
        PolyList LU; gen_polys(&LU, mons_lin, 4, 1, 2);
        Stats T; memset(&T, 0, sizeof T);
        for (int iu = 0; iu < LU.n; iu++) for (int iv = 0; iv < LU.n; iv++) {
            if (LU.list[iu].c[1] == 0 && LU.list[iv].c[1] == 0) continue;
            for (int ip = 0; ip < LP.n; ip++) for (int iq = 0; iq < LP.n; iq++) {
                Rule R; memset(&R, 0, sizeof R);
                R.rtype = R_NLIN_AB; R.btype = B_COUPLED; R.P = LP.list[ip]; R.Q = LP.list[iq];
                R.U = LU.list[iu]; R.V = LU.list[iv]; R.a0 = 1; R.b0 = 1;
                poly_str(&R.P, s1); poly_str(&R.Q, s2); poly_str(&R.U, s3); poly_str(&R.V, s4);
                snprintf(desc, sizeof desc, "a'=(%s)/(%s) b'=(%s)/(%s)", s1, s2, s3, s4);
                classify(&R, &T, "F", desc);
            }
        }
        printf("FAMILY F [nonlinear a'=P/Q deg<=2 coeff -1..1 <=2 terms, coupled linear b']: tested=%ld defined=%ld convergent=%ld hits=%ld near=%ld powers=%ld\n",
               T.tested, T.defined, T.conv, T.hits, T.near, T.powers);
    }
    printf("HIST base c=1: %ld, |c-1|<1e-3 (slow to 1): %ld, other bases: %ld; convergent non-power: %ld\n", basehist[0], basehist[1], basehist[2], conv_nonpower);
    return 0;
}
