# Experiment 2: flux scaling and summability threshold. Exact arithmetic only.
from fractions import Fraction as F
from sympy import Rational, symbols, limit, oo, simplify, summation, Symbol

def q_(d): return d * (d - 1) // 2
def f_(N, d): return d * (N - 1) - 1 - q_(d)
def kd_(N, d): return d * (N - 4) - q_(d) + 1

print("P2a: flux exponents, eq. (3:capacity): V^-f L^k_d, L = r V^2  =>  r^k_d V^(2 k_d - f)")
intro = {(5, 2): (2, -2), (5, 3): (1, -6), (6, 3): (4, -3)}
ok_a = True
for N in range(2, 13):
    for d in (2, 3):
        f, k = f_(N, d), kd_(N, d)
        er, eV = k, 2 * k - f
        line = '  N=%2d d=%d: f=%2d k_d=%2d -> r^%d V^(%d)' % (N, d, f, k, er, eV)
        if (N, d) in intro:
            good = (er, eV) == intro[(N, d)]
            ok_a &= good
            line += '   intro table: r^%d V^(%d)  %s' % (intro[(N, d)] + ('OK' if good else 'MISMATCH',))
        print(line)
print('P2a:', 'HIT' if ok_a else 'MISS')

# Table 1 of Paper I (label 1:table): ranges as closed intervals; None = empty
def table1(N, d):
    if N <= 4: return (None, None)
    if N == 5 and d == 2: return ((1, oo), None)
    if N == 5 and d == 3: return ((1, Rational(6, 5)), None)
    if N == 6 and d == 2: return ((1, oo), (0, oo))
    if N == 6 and d == 3: return ((1, oo), (3, oo))
    return ((1, oo), (0, oo))

print("\nP2b/P2c: threshold p_* = f/k_d compared with 3, and gamma ranges")
p = symbols('p', positive=True)
ok_b = True; ok_c = True
for N in range(2, 13):
    for d in (2, 3):
        f, k = f_(N, d), kd_(N, d)
        As, Ae = table1(N, d)
        if k <= 0:
            pred_expl = False
            ps = None
        else:
            ps = Rational(f, k)
            pred_expl = ps < 3
        table_expl = Ae is not None
        good_b = (pred_expl == table_expl)
        # N<=4: table empty for both; formula gives k_d <= 0
        if N <= 4:
            good_b = (k <= 0) and As is None and Ae is None
        ok_b &= good_b
        desc = '  N=%2d d=%d: k_d=%2d p_*=%s' % (N, d, k, ps)
        # gamma ranges
        if k > 0 and N >= 5:
            # superhyperbolic: p > max(3, p_*)
            lo_p = max(Rational(3), ps)
            g_at_lo = limit((p - 2) / (p - 3), p, lo_p, '+')
            g_at_inf = limit((p - 2) / (p - 3), p, oo)
            sup = tuple(sorted([g_at_inf, g_at_lo]))
            if ps < 3:
                e_lo = limit((p - 2) / (3 - p), p, ps, '+')
                e_hi = limit((p - 2) / (3 - p), p, 3, '-')
                ex = (e_lo, e_hi)
            else:
                ex = None
            tsup = None if As is None else (Rational(As[0]), As[1])
            tex = None if Ae is None else (Rational(Ae[0]), Ae[1])
            good_c = (sup == tsup) and (ex == tex)
            ok_c &= good_c
            desc += ' | superhyp gamma in (%s, %s) table %s | explosive gamma in %s table %s | %s' % (
                sup[0], sup[1], tsup, ('(%s, %s)' % ex) if ex else 'empty', ('[%s, %s]' % tex) if tex else 'empty', 'OK' if good_c and good_b else 'MISMATCH')
        else:
            desc += ' | no growing-flux schedule (k_d <= 0); table both empty: %s' % (As is None and Ae is None)
        print(desc)
print('P2b:', 'HIT' if ok_b else 'MISS')
print('P2c:', 'HIT' if ok_c else 'MISS')

print("\nWorked examples from Paper I (section 'Reading the powers from the flux'):")
for (N, d, pp) in [(6, 3, Rational(14, 5)), (5, 3, Rational(11))]:
    f, k = f_(N, d), kd_(N, d)
    ex = k - Rational(f, 1) / pp
    gamma = (pp - 2) / abs(pp - 3)
    print('  N=%d d=%d p=%s: f=%d k_d=%d, flux exponent k_d - f/p = %s, gamma = %s, diameter ~ V^(%s), duration ~ V^(%s)' % (N, d, pp, f, k, ex, gamma, pp - 2, pp - 3))

print("\nP2d: geometric duration sums, exact rationals")
for (N, d, pp, lam) in [(6, 3, Rational(14, 5), 32), (5, 3, 11, 2), (6, 3, Rational(11, 4), 16), (6, 2, Rational(5, 2), 4)]:
    r = Rational(lam) ** (pp - 3)   # ratio of consecutive durations
    if pp < 3:
        # remaining time / current duration = sum_{m>=0} r^m = 1/(1-r)
        part = sum(r ** m for m in range(0, 80))
        print('  N=%d d=%d p=%s lambda=%d: duration ratio %s < 1; partial remaining/current (80 terms) = %s; exact sum = %s' % (N, d, pp, lam, r, part, 1 / (1 - r)))
    else:
        # elapsed / current = sum_{m>=0} r^-m = 1/(1 - 1/r)
        part = sum(r ** (-m) for m in range(0, 80))
        print('  N=%d d=%d p=%s lambda=%d: duration ratio %s > 1; partial elapsed/current (80 terms) = %s; exact sum = %s' % (N, d, pp, lam, r, part, 1 / (1 - 1 / r)))
