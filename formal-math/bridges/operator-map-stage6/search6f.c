#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

// High-precision recheck for multiplicative a' = a * P(x,b)/Q(x,b)
static int recheck_mult(int p0, int p1, int p2, int q0, int q1, int q2,
                        int r0, int r1, int r2, int s0, int s1, int s2,
                        long double *out_rate) {
    // P(x,b) = (p0 + p1*b + p2*x) * (q0 + q1*b + q2*x)
    // Q(x,b) = (r0 + r1*b + r2*x) * (s0 + s1*b + s2*x)
    const long double xs[5] = {0.0L, 0.25L, 0.5L, 0.75L, 1.0L};
    long double L[5];
    const int N = 50000;
    for (int j = 0; j < 5; j++) {
        long double x = xs[j];
        long double a = 1.0L;
        long double a_half = 1.0L;
        for (int k = 1; k <= N; k++) {
            long double b = (long double)k;
            long double num = (p0 + p1*b + p2*x) * (q0 + q1*b + q2*x);
            long double den = (r0 + r1*b + r2*x) * (s0 + s1*b + s2*x);
            if (fabsl(den) < 1e-12L) return 0;
            a *= num / den;
            if (!isfinite(a) || fabsl(a) > 1e12L || fabsl(a) < 1e-12L) return 0;
            if (k == N / 2) a_half = a;
        }
        // Richardson extrapolation for O(1/N) error: L ≈ 2*a_N - a_{N/2}
        L[j] = 2.0L * a - a_half;
        if (!isfinite(L[j]) || L[j] <= 1e-6L) return 0;
        if (fabsl(a - a_half) > 1e-2L * fabsl(a)) return 0;
    }
    if (fabsl(L[0] - 1.0L) > 1e-4L) return 0;
    if (fabsl(L[4] - 1.0L) < 1e-3L) return 0; // constant
    long double e1 = fabsl(L[2] - L[1]*L[1]);
    long double e2 = fabsl(L[3] - L[1]*L[2]);
    long double e3 = fabsl(L[4] - L[2]*L[2]);
    if (e1 < 1e-5L && e2 < 1e-5L && e3 < 1e-5L) {
        *out_rate = logl(L[4]);
        return 1;
    }
    return 0;
}

// Fast check for multiplicative degree-2 factored form:
// P(x,b) = (p0 + p1*b + p2*x)(q0 + q1*b + q2*x)
// Q(x,b) = (r0 + r1*b + r2*x)(s0 + s1*b + s2*x)
// Necessary convergence conditions:
// 1. p1*q1 == r1*s1 (leading b^2 coeff matches, nonzero)
// 2. p1*(q0+q2*x) + q1*(p0+p2*x) == r1*(s0+s2*x) + s1*(r0+r2*x) identically in x:
//    i.e. p1*q0 + q1*p0 == r1*s0 + s1*r0  AND  p1*q2 + q1*p2 == r1*s2 + s1*r2
// 3. P != Q (not identically 1)
static void search_multiplicative(void) {
    printf("=== FAMILY 1: Multiplicative a' = a * P(x,b)/Q(x,b), b' = b + 1 ===\n");
    long long tested = 0, hits = 0;
    // Search p1, q1, r1, s1 in {1, 2, 3}, p0,q0,r0,s0 in {-2..2}, p2,q2,r2,s2 in {-2..2}
    // Enforce p1*q1 == r1*s1 and b^1 coeff matching!
    // To avoid duplicates, enforce p1 <= q1, r1 <= s1.
    int b_vals[3] = {1, 2, 3};
    // Track distinct rates found (within 1e-4)
    double seen_rates[200];
    int n_seen = 0;

    for (int ip1 = 0; ip1 < 3; ip1++)
    for (int iq1 = ip1; iq1 < 3; iq1++)
    for (int ir1 = 0; ir1 < 3; ir1++)
    for (int is1 = ir1; is1 < 3; is1++) {
        int p1 = b_vals[ip1], q1 = b_vals[iq1], r1 = b_vals[ir1], s1 = b_vals[is1];
        if (p1 * q1 != r1 * s1) continue;
        for (int p2 = -2; p2 <= 2; p2++)
        for (int q2 = -2; q2 <= 2; q2++)
        for (int r2 = -2; r2 <= 2; r2++)
        for (int s2 = -2; s2 <= 2; s2++) {
            if (p1 * q2 + q1 * p2 != r1 * s2 + s1 * r2) continue;
            if (p2 == 0 && q2 == 0 && r2 == 0 && s2 == 0) continue; // x-independent
            for (int p0 = -2; p0 <= 2; p0++)
            for (int q0 = -2; q0 <= 2; q0++)
            for (int r0 = -2; r0 <= 2; r0++)
            for (int s0 = -2; s0 <= 2; s0++) {
                if (p1 * q0 + q1 * p0 != r1 * s0 + s1 * r0) continue;
                // Check not identically 1 (compare constant-in-b term p0*q0, p0*q2+q0*p2, p2*q2)
                if (p0*q0 == r0*s0 && (p0*q2 + q0*p2) == (r0*s2 + s0*r2) && p2*q2 == r2*s2) continue;
                tested++;
                // Quick 500-step check at x = 0, 0.25, 0.5, 1.0
                const double xs[4] = {0.0, 0.25, 0.5, 1.0};
                double L[4];
                int ok = 1;
                for (int j = 0; j < 4; j++) {
                    double x = xs[j];
                    double a = 1.0;
                    for (int k = 1; k <= 400; k++) {
                        double b = (double)k;
                        double num = (p0 + p1*b + p2*x) * (q0 + q1*b + q2*x);
                        double den = (r0 + r1*b + r2*x) * (s0 + s1*b + s2*x);
                        if (fabs(den) < 1e-9 || num * den <= 0) { ok = 0; break; }
                        a *= num / den;
                    }
                    if (!ok || !isfinite(a) || a <= 1e-5 || a > 1e5) { ok = 0; break; }
                    L[j] = a;
                }
                if (!ok) continue;
                if (fabs(L[0] - 1.0) > 2e-2) continue;
                if (fabs(L[3] - 1.0) < 5e-3) continue;
                if (fabs(L[2] - L[1]*L[1]) > 2e-2 || fabs(L[3] - L[2]*L[2]) > 2e-2) continue;
                long double rate = 0;
                if (recheck_mult(p0,p1,p2, q0,q1,q2, r0,r1,r2, s0,s1,s2, &rate)) {
                    hits++;
                    int dup = 0;
                    for (int i = 0; i < n_seen; i++) {
                        if (fabs((double)rate - seen_rates[i]) < 1e-4) { dup = 1; break; }
                    }
                    if (!dup && n_seen < 200) {
                        seen_rates[n_seen++] = (double)rate;
                        printf("  [MULT HIT] P=(%d+%db+%dx)(%d+%db+%dx) / Q=(%d+%db+%dx)(%d+%db+%dx) -> rate=%.10Lf (B=%.10Lf)%s\n",
                               p0,p1,p2, q0,q1,q2, r0,r1,r2, s0,s1,s2, rate, expl(rate),
                               fabsl(rate - 1.0L) < 1e-3L ? "  <-- EXP(X)!!" : "");
                    }
                }
            }
        }
    }
    printf("Family 1 summary: tested=%lld valid degree-matched pairs, total_hits=%lld, distinct_rates=%d\n\n",
           tested, hits, n_seen);
}

// Family 2: Affine a' = alpha(x,b)*a + beta(x,b), b' = b + 1
// Search linear/quadratic rational alpha and beta with small integer coeffs.
static int recheck_affine(
    int a0, int a1, int a2, int b0, int b1, int b2,
    int c0, int c1, int c2, int d0, int d1, int d2,
    int s0_num, int s0_den, long double *out_rate, int mode) {
    // mode 0: alpha = (a0+a1*b+a2*x)/(b0+b1*b+b2*x), beta = (c0+c1*b+c2*x)/(d0+d1*b+d2*x)
    // mode 1: beta has b^2 in den: beta = (c0+c1*b+c2*x)/((d0+d1*b+d2*x)*(b+1))
    const long double xs[5] = {0.0L, 0.25L, 0.5L, 0.75L, 1.0L};
    long double L[5];
    const int N = 20000;
    for (int j = 0; j < 5; j++) {
        long double x = xs[j];
        long double a = (long double)s0_num / (long double)s0_den;
        long double a_half = a;
        for (int k = 1; k <= N; k++) {
            long double b = (long double)k;
            long double aden = b0 + b1*b + b2*x;
            long double bden = (d0 + d1*b + d2*x) * (mode == 1 ? (b + 1.0L) : 1.0L);
            if (fabsl(aden) < 1e-12L || fabsl(bden) < 1e-12L) return 0;
            long double alpha = (a0 + a1*b + a2*x) / aden;
            long double beta = (c0 + c1*b + c2*x) / bden;
            a = alpha * a + beta;
            if (!isfinite(a) || fabsl(a) > 1e10L) return 0;
            if (k == N / 2) a_half = a;
        }
        L[j] = 2.0L * a - a_half;
        if (!isfinite(L[j]) || L[j] <= 1e-6L) return 0;
        if (fabsl(a - a_half) > 1e-2L * fabsl(a)) return 0;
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

static void search_affine(void) {
    printf("=== FAMILY 2: Affine a' = alpha(x,b)*a + beta(x,b), b' = b + 1 ===\n");
    long long tested = 0, hits = 0;
    double seen_rates[100];
    int n_seen = 0;
    // Subfamily 2A: alpha = (a0 + a1*b + a2*x)/(b0 + b1*b + b2*x) with |alpha(inf)| < 1 (contractive, e.g. a1=0, b1=1 -> alpha ~ O(1/b))
    // AND Subfamily 2B: alpha = (b + a0 + a2*x)/(b + b0 + b2*x) with beta = (c0 + c2*x)/((b + d0 + d2*x)*(b+1))
    // First 2A: a1 in {0,1}, b1 in {1,2}, a0,a2,b0,b2 in {-1,0,1}, c0,c1,c2 in {-1,0,1}, d0,d2 in {-1,0,1}, d1=1
    for (int mode = 0; mode <= 1; mode++)
    for (int a1 = 0; a1 <= 1; a1++)
    for (int b1 = 1; b1 <= 2; b1++) {
        if (a1 == 1 && b1 == 2) continue; // ratio 1/2 contractive is fine, keep a1<=b1
        for (int a0 = -1; a0 <= 1; a0++)
        for (int a2 = -1; a2 <= 1; a2++)
        for (int b0 = -1; b0 <= 1; b0++)
        for (int b2 = -1; b2 <= 1; b2++)
        for (int c0 = -1; c0 <= 1; c0++)
        for (int c2 = -1; c2 <= 1; c2++) {
            if (c0 == 0 && c2 == 0) continue; // beta = 0 is pure multiplicative
            if (a2 == 0 && b2 == 0 && c2 == 0) continue; // x-independent
            int c1 = 0;
            int d1 = 1;
            for (int d0 = 0; d0 <= 1; d0++)
            for (int d2 = -1; d2 <= 1; d2++) {
                tested++;
                const double xs[4] = {0.0, 0.25, 0.5, 1.0};
                double L[4];
                int ok = 1;
                for (int j = 0; j < 4; j++) {
                    double x = xs[j];
                    double a = 1.0;
                    for (int k = 1; k <= 300; k++) {
                        double b = (double)k;
                        double aden = b0 + b1*b + b2*x;
                        double bden = (d0 + d1*b + d2*x) * (mode == 1 ? (b + 1.0) : 1.0);
                        if (fabs(aden) < 1e-9 || fabs(bden) < 1e-9) { ok = 0; break; }
                        a = ((a0 + a1*b + a2*x) / aden) * a + (c0 + c1*b + c2*x) / bden;
                        if (!isfinite(a) || fabs(a) > 1e8) { ok = 0; break; }
                    }
                    if (!ok || a <= 1e-4 || a > 1e4) { ok = 0; break; }
                    L[j] = a;
                }
                if (!ok) continue;
                if (fabs(L[0] - 1.0) > 2e-2) continue;
                if (fabs(L[3] - 1.0) < 5e-3) continue;
                if (fabs(L[2] - L[1]*L[1]) > 2e-2 || fabs(L[3] - L[2]*L[2]) > 2e-2) continue;
                long double rate = 0;
                if (recheck_affine(a0,a1,a2, b0,b1,b2, c0,c1,c2, d0,d1,d2, 1,1, &rate, mode)) {
                    hits++;
                    int dup = 0;
                    for (int i = 0; i < n_seen; i++)
                        if (fabs((double)rate - seen_rates[i]) < 1e-4) { dup = 1; break; }
                    if (!dup && n_seen < 100) {
                        seen_rates[n_seen++] = (double)rate;
                        printf("  [AFFINE HIT m=%d] alpha=(%d+%db+%dx)/(%d+%db+%dx), beta=(%d+%dx)/((%d+b+%dx)%s) -> rate=%.10Lf (B=%.10Lf)%s\n",
                               mode, a0,a1,a2, b0,b1,b2, c0,c2, d0,d2, mode?"*(b+1)":"", rate, expl(rate),
                               fabsl(rate - 1.0L) < 1e-3L ? "  <-- EXP(X)!!" : "");
                    }
                }
            }
        }
    }
    printf("Family 2 summary: tested=%lld, total_hits=%lld, distinct_rates=%d\n\n", tested, hits, n_seen);
}

// Family 3: Forward Mobius a' = (A a + B) / (C a + D), b' = b + 1
// For convergence of left product M_n ... M_1(a0), projectively M(x,b) -> I as b -> inf,
// i.e., A = b^2 + ..., D = b^2 + ..., B = O(1), C = O(1) (or A = b + a0 + a2*x, D = b + d0 + d2*x, B = b0 + b2*x, C = c0 + c2*x,
// wait: M_n = I + (1/b) * U(x) + O(1/b^2) has det ~ 1, trace ~ 2; if U(x) != 0, M_n ... M_1 diverges unless U(x) = 0 or nilpotent?
// Let's test BOTH O(1/b) and O(1/b^2) perturbations of I, plus general degree-1 Mobius!
static int recheck_mobius(int a0, int a2, int b0, int b2, int c0, int c2, int d0, int d2,
                          int deg_I, long double *out_rate) {
    // M(x, b) = [ b^deg_I + a0 + a2*x,  b0 + b2*x ; c0 + c2*x,  b^deg_I + d0 + d2*x ]
    const long double xs[5] = {0.0L, 0.25L, 0.5L, 0.75L, 1.0L};
    long double L[5];
    const int N = 20000;
    for (int j = 0; j < 5; j++) {
        long double x = xs[j];
        long double a = 1.0L, a_half = 1.0L;
        for (int k = 1; k <= N; k++) {
            long double b = (long double)k;
            long double bp = (deg_I == 2) ? (b * b) : b;
            long double A = bp + a0 + a2*x;
            long double B = b0 + b2*x;
            long double C = c0 + c2*x;
            long double D = bp + d0 + d2*x;
            long double den = C * a + D;
            if (fabsl(den) < 1e-12L) return 0;
            a = (A * a + B) / den;
            if (!isfinite(a) || fabsl(a) > 1e10L) return 0;
            if (k == N / 2) a_half = a;
        }
        L[j] = 2.0L * a - a_half;
        if (!isfinite(L[j]) || L[j] <= 1e-6L) return 0;
        if (fabsl(a - a_half) > 1e-2L * fabsl(a)) return 0;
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

static void search_mobius(void) {
    printf("=== FAMILY 3: Forward Mobius a' = (A a + B)/(C a + D), b' = b + 1 ===\n");
    long long tested = 0, hits = 0;
    double seen_rates[100];
    int n_seen = 0;
    for (int deg_I = 1; deg_I <= 2; deg_I++)
    for (int a0 = -1; a0 <= 1; a0++)
    for (int a2 = -1; a2 <= 1; a2++)
    for (int b0 = -1; b0 <= 1; b0++)
    for (int b2 = -1; b2 <= 1; b2++)
    for (int c0 = -1; c0 <= 1; c0++)
    for (int c2 = -1; c2 <= 1; c2++)
    for (int d0 = -1; d0 <= 1; d0++)
    for (int d2 = -1; d2 <= 1; d2++) {
        if (c0 == 0 && c2 == 0) continue; // affine already tested
        if (a2 == 0 && b2 == 0 && c2 == 0 && d2 == 0) continue; // x-independent
        tested++;
        const double xs[4] = {0.0, 0.25, 0.5, 1.0};
        double L[4];
        int ok = 1;
        for (int j = 0; j < 4; j++) {
            double x = xs[j];
            double a = 1.0;
            for (int k = 1; k <= 250; k++) {
                double b = (double)k;
                double bp = (deg_I == 2) ? (b * b) : b;
                double den = (c0 + c2*x)*a + (bp + d0 + d2*x);
                if (fabs(den) < 1e-9) { ok = 0; break; }
                a = ((bp + a0 + a2*x)*a + (b0 + b2*x)) / den;
                if (!isfinite(a) || fabs(a) > 1e8) { ok = 0; break; }
            }
            if (!ok || a <= 1e-4 || a > 1e4) { ok = 0; break; }
            L[j] = a;
        }
        if (!ok) continue;
        if (fabs(L[0] - 1.0) > 2e-2) continue;
        if (fabs(L[3] - 1.0) < 5e-3) continue;
        if (fabs(L[2] - L[1]*L[1]) > 2e-2 || fabs(L[3] - L[2]*L[2]) > 2e-2) continue;
        long double rate = 0;
        if (recheck_mobius(a0,a2, b0,b2, c0,c2, d0,d2, deg_I, &rate)) {
            hits++;
            int dup = 0;
            for (int i = 0; i < n_seen; i++)
                if (fabs((double)rate - seen_rates[i]) < 1e-4) { dup = 1; break; }
            if (!dup && n_seen < 100) {
                seen_rates[n_seen++] = (double)rate;
                printf("  [MOBIUS HIT d=%d] A=b^%d+%d+%dx, B=%d+%dx, C=%d+%dx, D=b^%d+%d+%dx -> rate=%.10Lf (B=%.10Lf)%s\n",
                       deg_I, deg_I, a0,a2, b0,b2, c0,c2, deg_I, d0,d2, rate, expl(rate),
                       fabsl(rate - 1.0L) < 1e-3L ? "  <-- EXP(X)!!" : "");
            }
        }
    }
    printf("Family 3 summary: tested=%lld, total_hits=%lld, distinct_rates=%d\n\n", tested, hits, n_seen);
}

int main(void) {
    search_multiplicative();
    search_affine();
    search_mobius();
    return 0;
}
