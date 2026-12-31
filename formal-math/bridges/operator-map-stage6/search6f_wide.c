#include <stdio.h>
#include <stdlib.h>
#include <math.h>

// Helper: test convergence & exponential functional equation at 5 points in long double
static int verify_exp(const long double L[5], const long double aN[5], const long double aHalf[5], long double *out_rate) {
    for (int j = 0; j < 5; j++) {
        if (!isfinite(L[j]) || L[j] <= 1e-6L || L[j] > 1e6L) return 0;
        if (fabsl(aN[j] - aHalf[j]) > 2e-2L * fabsl(aN[j]) + 1e-6L) return 0;
    }
    if (fabsl(L[0] - 1.0L) > 1e-4L) return 0;
    if (fabsl(L[4] - 1.0L) < 1e-3L) return 0;
    long double e1 = fabsl(L[2] - L[1]*L[1]);
    long double e2 = fabsl(L[3] - L[1]*L[2]);
    long double e3 = fabsl(L[4] - L[2]*L[2]);
    if (e1 < 1e-4L && e2 < 1e-4L && e3 < 1e-4L) {
        *out_rate = logl(L[4]);
        return 1;
    }
    return 0;
}

// 1B: Unfactored degree-2 multiplicative P(x,b)/Q(x,b) with matching b^2 and b^1 coeffs:
// Q(x,b) = c*b^2 + (q1 + q2*x)*b + (q3 + q4*x + q5*x^2)
// P(x,b) = Q(x,b) + (r0 + r1*x + r2*x^2)  (since deg_b(P - Q) <= 0!)
static void search_mult_unfactored(void) {
    printf("=== FAMILY 1B: Unfactored Degree-2 Multiplicative (includes irreducible quadratics) ===\n");
    long long tested = 0, hits = 0;
    double seen_rates[200];
    int n_seen = 0;
    const double xs4[4] = {0.0, 0.25, 0.5, 1.0};
    const long double xs5[5] = {0.0L, 0.25L, 0.5L, 0.75L, 1.0L};

    // c in {1, 2, 4}, q1 in {-2..2}, q2 in {-2..2}, q3 in {-1..1}, q4 in {-2..2}, q5 in {-1..1},
    // r0 in {-1..1}, r1 in {-2..2}, r2 in {-1..1}
    // Note: our 2^x example has c=4, Q=4b^2 + (-2+4x)b - 2x, P-Q = x^2 + x -> q1=-2,q2=4,q3=0,q4=-2,q5=0, r0=0,r1=1,r2=1!
    // Let's include c=4 with q2 in {-4,-2,0,2,4} so it rediscovers 2^x in unfactored form too!
    int c_vals[2] = {1, 4};
    for (int ic = 0; ic < 2; ic++) {
        int c = c_vals[ic];
        int q2_step = (c == 4) ? 2 : 1;
        for (int q1 = -2; q1 <= 2; q1++)
        for (int q2 = -2*q2_step; q2 <= 2*q2_step; q2 += q2_step)
        for (int q3 = -1; q3 <= 1; q3++)
        for (int q4 = -2; q4 <= 2; q4++)
        for (int q5 = -1; q5 <= 1; q5++)
        for (int r0 = -1; r0 <= 1; r0++)
        for (int r1 = -1; r1 <= 1; r1++)
        for (int r2 = -1; r2 <= 1; r2++) {
            if (r0 == 0 && r1 == 0 && r2 == 0) continue;
            if (q2 == 0 && q4 == 0 && q5 == 0 && r1 == 0 && r2 == 0) continue;
            // At x=0, need P(0,b)/Q(0,b) -> product = 1; fastest filter: if r0 != 0 and L(0) != 1, usually fails, keep anyway
            tested++;
            double L[4];
            int ok = 1;
            for (int j = 0; j < 4; j++) {
                double x = xs4[j];
                double a = 1.0;
                double q_b = q1 + q2*x;
                double q_0 = q3 + q4*x + q5*x*x;
                double r_0 = r0 + r1*x + r2*x*x;
                for (int k = 1; k <= 250; k++) {
                    double b = (double)k;
                    double den = c*b*b + q_b*b + q_0;
                    if (fabs(den) < 1e-9) { ok = 0; break; }
                    double fac = 1.0 + r_0 / den;
                    if (fac <= 0) { ok = 0; break; }
                    a *= fac;
                }
                if (!ok || !isfinite(a) || a <= 1e-5 || a > 1e5) { ok = 0; break; }
                L[j] = a;
            }
            if (!ok) continue;
            if (fabs(L[0] - 1.0) > 2e-2 || fabs(L[3] - 1.0) < 5e-3) continue;
            if (fabs(L[2] - L[1]*L[1]) > 2e-2 || fabs(L[3] - L[2]*L[2]) > 2e-2) continue;
            // High-precision recheck
            long double L5[5], aN[5], aH[5];
            int ok5 = 1;
            const int N = 50000;
            for (int j = 0; j < 5; j++) {
                long double x = xs5[j];
                long double a = 1.0L, ah = 1.0L;
                long double q_b = q1 + q2*x;
                long double q_0 = q3 + q4*x + q5*x*x;
                long double r_0 = r0 + r1*x + r2*x*x;
                for (int k = 1; k <= N; k++) {
                    long double b = (long double)k;
                    long double den = c*b*b + q_b*b + q_0;
                    if (fabsl(den) < 1e-12L) { ok5 = 0; break; }
                    a *= (1.0L + r_0 / den);
                    if (!isfinite(a) || fabsl(a) > 1e10L) { ok5 = 0; break; }
                    if (k == N/2) ah = a;
                }
                if (!ok5) break;
                aN[j] = a; aH[j] = ah; L5[j] = 2.0L*a - ah;
            }
            long double rate = 0;
            if (ok5 && verify_exp(L5, aN, aH, &rate)) {
                hits++;
                int dup = 0;
                for (int i = 0; i < n_seen; i++)
                    if (fabs((double)rate - seen_rates[i]) < 1e-4) { dup = 1; break; }
                if (!dup && n_seen < 200) {
                    seen_rates[n_seen++] = (double)rate;
                    printf("  [MULT-1B HIT] Q=%db^2+(%d+%dx)b+(%d+%dx+%dx^2), P-Q=%d+%dx+%dx^2 -> rate=%.10Lf (B=%.10Lf)%s\n",
                           c, q1,q2, q3,q4,q5, r0,r1,r2, rate, expl(rate),
                           fabsl(rate - 1.0L) < 1e-3L ? "  <-- EXP(X)!!" : "");
                }
            }
        }
    }
    printf("Family 1B summary: tested=%lld, total_hits=%lld, distinct_rates=%d\n\n", tested, hits, n_seen);
}

// 1C: Degree-3 factored multiplicative (checking 3^x, (3/2)^x, etc.)
// P(x,b) = (3b - 2 + s*x)(3b - 1 + s*x)(3b + s*x) / (3(b + s*x)(3b - 2)(3b - 1)) -> 3^(s*x)!
// Search general degree-3 of form ((r*b + p0 + p2*x)(r*b + q0 + q2*x)(r*b + t0 + t2*x)) / (r*(b + u0 + u2*x)(r*b + v0)(r*b + w0))
static void search_mult_deg3_verify(void) {
    printf("=== FAMILY 1C: Degree-3 Gauss-Multiplication Check (r = 3, 4, 5) ===\n");
    const long double xs5[5] = {0.0L, 0.25L, 0.5L, 0.75L, 1.0L};
    int rs[4] = {2, 3, 4, 5};
    for (int ir = 0; ir < 4; ir++) {
        int r = rs[ir];
        long double L5[5], aN[5], aH[5];
        const int N = 30000;
        for (int j = 0; j < 5; j++) {
            long double x = xs5[j];
            long double a = 1.0L, ah = 1.0L;
            for (int k = 1; k <= N; k++) {
                long double b = (long double)k;
                long double num = 1.0L, den = (long double)r * (b + x);
                for (int m = 0; m < r; m++) num *= (r * b - m + x);
                for (int m = 1; m < r; m++) den *= (r * b - m);
                a *= num / den;
                if (k == N/2) ah = a;
            }
            aN[j] = a; aH[j] = ah; L5[j] = 2.0L*a - ah;
        }
        long double rate = 0;
        int ok = verify_exp(L5, aN, aH, &rate);
        printf("  r=%d: ok=%d, rate=%.10Lf (ln %d = %.10Lf), B=%.10Lf\n",
               r, ok, rate, r, logl((long double)r), expl(rate));
    }
    printf("\n");
}

// 3B: Wider Forward Mobius with b^1 terms in B and C and b^2 in A, D:
// A = b^2 + a1*b + a2*x*b + a0,  B = b1*x*b + b0*x
// C = c1*x*b + c0*x,             D = b^2 + d1*b + d2*x*b + d0
static void search_mobius_wide(void) {
    printf("=== FAMILY 3B: Wider Forward Mobius (O(1/b) + O(1/b^2) matrix perturbations) ===\n");
    long long tested = 0, hits = 0;
    const double xs4[4] = {0.0, 0.25, 0.5, 1.0};
    const long double xs5[5] = {0.0L, 0.25L, 0.5L, 0.75L, 1.0L};
    for (int a1 = -1; a1 <= 1; a1++)
    for (int a2 = -1; a2 <= 1; a2++)
    for (int d1 = -1; d1 <= 1; d1++)
    for (int d2 = -1; d2 <= 1; d2++)
    for (int b1 = -1; b1 <= 1; b1++)
    for (int b0 = -1; b0 <= 1; b0++)
    for (int c1 = -1; c1 <= 1; c1++)
    for (int c0 = -1; c0 <= 1; c0++)
    for (int a0 = -1; a0 <= 1; a0++) {
        int d0 = 0;
        if (c1 == 0 && c0 == 0) continue;
        if (a2 == 0 && d2 == 0 && b1 == 0 && b0 == 0 && c1 == 0 && c0 == 0) continue;
        // Trace-free / convergence check at O(1/b): if a2 != d2 or b1 != 0 or c1 != 0, still test!
        tested++;
        double L[4];
        int ok = 1;
        for (int j = 0; j < 4; j++) {
            double x = xs4[j];
            double a = 1.0;
            for (int k = 1; k <= 250; k++) {
                double b = (double)k;
                double A = b*b + (a1 + a2*x)*b + a0;
                double B = (b1*b + b0)*x;
                double C = (c1*b + c0)*x;
                double D = b*b + (d1 + d2*x)*b + d0;
                double den = C*a + D;
                if (fabs(den) < 1e-9) { ok = 0; break; }
                a = (A*a + B) / den;
                if (!isfinite(a) || fabs(a) > 1e8) { ok = 0; break; }
            }
            if (!ok || a <= 1e-4 || a > 1e4) { ok = 0; break; }
            L[j] = a;
        }
        if (!ok) continue;
        if (fabs(L[0] - 1.0) > 2e-2 || fabs(L[3] - 1.0) < 5e-3) continue;
        if (fabs(L[2] - L[1]*L[1]) > 2e-2 || fabs(L[3] - L[2]*L[2]) > 2e-2) continue;
        long double L5[5], aN[5], aH[5];
        int ok5 = 1;
        const int N = 20000;
        for (int j = 0; j < 5; j++) {
            long double x = xs5[j];
            long double a = 1.0L, ah = 1.0L;
            for (int k = 1; k <= N; k++) {
                long double b = (long double)k;
                long double A = b*b + (a1 + a2*x)*b + a0;
                long double B = (b1*b + b0)*x;
                long double C = (c1*b + c0)*x;
                long double D = b*b + (d1 + d2*x)*b + d0;
                long double den = C*a + D;
                if (fabsl(den) < 1e-12L) { ok5 = 0; break; }
                a = (A*a + B) / den;
                if (!isfinite(a) || fabsl(a) > 1e10L) { ok5 = 0; break; }
                if (k == N/2) ah = a;
            }
            if (!ok5) break;
            aN[j] = a; aH[j] = ah; L5[j] = 2.0L*a - ah;
        }
        long double rate = 0;
        if (ok5 && verify_exp(L5, aN, aH, &rate)) {
            hits++;
            printf("  [MOBIUS-3B HIT] a1=%d a2=%d a0=%d d1=%d d2=%d b1=%d b0=%d c1=%d c0=%d -> rate=%.10Lf (B=%.10Lf)%s\n",
                   a1,a2,a0, d1,d2, b1,b0, c1,c0, rate, expl(rate),
                   fabsl(rate - 1.0L) < 1e-3L ? "  <-- EXP(X)!!" : "");
        }
    }
    printf("Family 3B summary: tested=%lld, total_hits=%lld\n\n", tested, hits);
}

// 4: Bounded Nonlinear (quadratic in a) and Non-counter b' (b' = b/2, b' = 2b, b' = b + a)
static void search_nonlinear_and_noncounter(void) {
    printf("=== FAMILY 4: Nonlinear in a (b'=b+1) & Non-counter b' (b'=b/2, 2b, b+a) ===\n");
    long long tested = 0, hits = 0;
    const double xs4[4] = {0.0, 0.25, 0.5, 1.0};
    const long double xs5[5] = {0.0L, 0.25L, 0.5L, 0.75L, 1.0L};

    // 4A: Nonlinear a' = a + (p1*a + p2*a^2 + p3*x + p4*a*x) / (b^2 + q1*b + q2*a + q3*x), b' = b + 1
    for (int p1 = -1; p1 <= 1; p1++)
    for (int p2 = -1; p2 <= 1; p2++)
    for (int p3 = -1; p3 <= 1; p3++)
    for (int p4 = -1; p4 <= 1; p4++)
    for (int q1 = -1; q1 <= 1; q1++)
    for (int q2 = -1; q2 <= 1; q2++)
    for (int q3 = -1; q3 <= 1; q3++) {
        if (p2 == 0 && q2 == 0) continue; // linear/affine already covered
        if (p3 == 0 && p4 == 0 && q3 == 0) continue;
        tested++;
        double L[4];
        int ok = 1;
        for (int j = 0; j < 4; j++) {
            double x = xs4[j], a = 1.0;
            for (int k = 1; k <= 250; k++) {
                double b = (double)k;
                double den = b*b + q1*b + q2*a + q3*x;
                if (fabs(den) < 1e-9) { ok = 0; break; }
                a = a + (p1*a + p2*a*a + p3*x + p4*a*x) / den;
                if (!isfinite(a) || fabs(a) > 1e8) { ok = 0; break; }
            }
            if (!ok || a <= 1e-4 || a > 1e4) { ok = 0; break; }
            L[j] = a;
        }
        if (!ok) continue;
        if (fabs(L[0] - 1.0) > 2e-2 || fabs(L[3] - 1.0) < 5e-3) continue;
        if (fabs(L[2] - L[1]*L[1]) > 2e-2 || fabs(L[3] - L[2]*L[2]) > 2e-2) continue;
        long double L5[5], aN[5], aH[5];
        int ok5 = 1;
        const int N = 20000;
        for (int j = 0; j < 5; j++) {
            long double x = xs5[j], a = 1.0L, ah = 1.0L;
            for (int k = 1; k <= N; k++) {
                long double b = (long double)k;
                long double den = b*b + q1*b + q2*a + q3*x;
                if (fabsl(den) < 1e-12L) { ok5 = 0; break; }
                a = a + (p1*a + p2*a*a + p3*x + p4*a*x) / den;
                if (!isfinite(a) || fabsl(a) > 1e10L) { ok5 = 0; break; }
                if (k == N/2) ah = a;
            }
            if (!ok5) break;
            aN[j] = a; aH[j] = ah; L5[j] = 2.0L*a - ah;
        }
        long double rate = 0;
        if (ok5 && verify_exp(L5, aN, aH, &rate)) {
            hits++;
            printf("  [NONLIN-4A HIT] p=(%d,%d,%d,%d) q=(%d,%d,%d) -> rate=%.10Lf (B=%.10Lf)%s\n",
                   p1,p2,p3,p4, q1,q2,q3, rate, expl(rate),
                   fabsl(rate - 1.0L) < 1e-3L ? "  <-- EXP(X)!!" : "");
        }
    }

    // 4B: Non-counter b' = b/2 with (a0, b0) = (1, x), a' = a * (1 + p1*b + p2*b^2) / (1 + q1*b + q2*b^2)
    // and b' = b + a with (a0, b0) = (1, 1)
    for (int p1 = -2; p1 <= 2; p1++)
    for (int p2 = -2; p2 <= 2; p2++)
    for (int q1 = -2; q1 <= 2; q1++)
    for (int q2 = -2; q2 <= 2; q2++) {
        if (p1 == q1 && p2 == q2) continue;
        tested++;
        long double L5[5], aN[5], aH[5];
        int ok5 = 1;
        for (int j = 0; j < 5; j++) {
            long double a = 1.0L, b = xs5[j], ah = 1.0L;
            for (int k = 1; k <= 60; k++) {
                long double den = 1.0L + q1*b + q2*b*b;
                if (fabsl(den) < 1e-12L) { ok5 = 0; break; }
                a *= (1.0L + p1*b + p2*b*b) / den;
                b *= 0.5L;
                if (!isfinite(a) || fabsl(a) > 1e10L) { ok5 = 0; break; }
                if (k == 30) ah = a;
            }
            if (!ok5) break;
            aN[j] = a; aH[j] = ah; L5[j] = a;
        }
        long double rate = 0;
        if (ok5 && verify_exp(L5, aN, aH, &rate)) {
            hits++;
            printf("  [HALVING-4B HIT] p=(%d,%d) q=(%d,%d) -> rate=%.10Lf (B=%.10Lf)%s\n",
                   p1,p2, q1,q2, rate, expl(rate),
                   fabsl(rate - 1.0L) < 1e-3L ? "  <-- EXP(X)!!" : "");
        }
    }

    printf("Family 4 summary: tested=%lld, total_hits=%lld\n\n", tested, hits);
}

int main(void) {
    search_mult_unfactored();
    search_mult_deg3_verify();
    search_mobius_wide();
    search_nonlinear_and_noncounter();
    return 0;
}
