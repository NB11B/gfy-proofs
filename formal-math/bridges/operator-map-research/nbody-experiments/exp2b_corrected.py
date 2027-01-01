# Post-hoc diagnostic (NOT preregistered): apply the paper's stated hypothesis p = 2 + rho > 2.
from sympy import Rational, symbols, limit, oo
def q_(d): return d * (d - 1) // 2
def f_(N, d): return d * (N - 1) - 1 - q_(d)
def kd_(N, d): return d * (N - 4) - q_(d) + 1
def table_expl_lo(N, d):
    if N == 6 and d == 3: return 3
    if N >= 6: return 0
    return None
p = symbols('p', positive=True)
allok = True
for N in range(6, 13):
    for d in (2, 3):
        ps = Rational(f_(N, d), kd_(N, d))
        lo_p = max(Rational(2), ps)
        e_lo = limit((p - 2) / (3 - p), p, lo_p, '+')
        ok = e_lo == table_expl_lo(N, d)
        allok &= ok
        print('N=%2d d=%d p_*=%s lower admissible p=%s -> explosive gamma lower end %s, table %s %s' % (N, d, ps, lo_p, e_lo, table_expl_lo(N, d), 'OK' if ok else 'MISMATCH'))
print('corrected check all OK:', allok)
