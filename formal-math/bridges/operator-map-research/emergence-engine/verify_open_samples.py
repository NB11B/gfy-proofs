from fractions import Fraction
from series_ops import make_seeds, make_atomic_ops, op_Fix
from bridge_detectors import fast_nullspace, get_exp, _mul_series, _dilate, _shift_x

seeds = make_seeds(50)
ops = make_atomic_ops()

# Test 1: Fix(Fix(1; J2); Jq_1/2) -> check exact order-3 mixed(n, 2^-n) with N=50
f1 = op_Fix(op_Fix(seeds["1"], ops["J2"]), ops["Jq_1/2"])
s1 = f1.coeffs[:50]
p2 = [Fraction(1, 2)**n for n in range(50)]
for dn, dq in [(2, 1), (2, 2), (2, 3)]:
    ms = [(i, j) for i in range(dn + 1) for j in range(dq + 1)]
    R = 3
    nc = (R + 1) * len(ms)
    fe = nc + 2
    if fe + R >= 50: continue
    rows = [[s1[n+r] * Fraction(n**i, 1) * (p2[n]**j) for r in range(R+1) for i, j in ms] for n in range(fe)]
    v = fast_nullspace(rows, nc)
    if v is not None and any(x != 0 for x in v[R*len(ms):]):
        ok = all(sum(v[r*len(ms)+idx]*s1[n+r]*Fraction(n**i,1)*(p2[n]**j) for r in range(R+1) for idx,(i,j) in enumerate(ms))==0 for n in range(fe, 50-R))
        if ok:
            print(f"[PASS] Test 1: Fix(Fix(1;J2);Jq_1/2) CLOSED by order-3 mixed(n,2^-n) bideg=({dn},{dq}) (validated on {50-R-fe} terms)")
            break

# Test 2: Fix(Fix(1; Jq_1/2); Jq_1/3) -> check order-2 multi-basic with full bideg (1,1) or (2,1) in (2^-n, 3^-n)
# Note: (I - Jq_1/3) f = e_{1/2} => [n]_{1/3} f_n - f_{n-1} = [n]_{1/3} e_{1/2,n}
# Applying [n+1]_{1/2} E - 1 to e_{1/2,n} gives order-2 recurrence with coefficients in [n]_{1/2}*[n]_{1/3} -> span {1, 2^-n, 3^-n, 6^-n}!
# Wait: why did Test 2 fail at N=40? Because we shifted by 1! Let's check R=2 with basis {1, p2, p3, p2*p3, p2^2, p3^2, p2^2*p3, p2*p3^2} (8*3=24 cols, N=50)!
f2 = op_Fix(op_Fix(seeds["1"], ops["Jq_1/2"]), ops["Jq_1/3"])
s2 = f2.coeffs[:50]
p3 = [Fraction(1, 3)**n for n in range(50)]
def mb_full(n):
    return [Fraction(1,1), p2[n], p3[n], p2[n]*p3[n], p2[n]**2, p3[n]**2, p2[n]**2*p3[n], p2[n]*p3[n]**2]
R2 = 2
nc2 = (R2 + 1) * 8
fe2 = nc2 + 3
rows2 = [[s2[n+r]*bk for r in range(R2+1) for bk in mb_full(n)] for n in range(1, fe2+1)]
v2 = fast_nullspace(rows2, nc2)
if v2 is not None and any(x != 0 for x in v2[R2*8:]):
    ok2 = all(sum(v2[r*8+idx]*s2[n+r]*bk for r in range(R2+1) for idx,bk in enumerate(mb_full(n)))==0 for n in range(fe2+1, 50-R2))
    print(f"[{'PASS' if ok2 else 'FAIL'}] Test 2: Fix(Fix(1;Jq_1/2);Jq_1/3) CLOSED by order-2 multi_basic(2^-n,3^-n) (validated on {50-R2-fe2-1} terms)")

# Test 3b: D(takagi_egf) -> 1st-order differential-dilation FEq!
# Recall x^2 Phi_T(x) - (x^2/4)(1 + e^{x/2}) Phi_T(x/2) = 1 - 2 e^{x/2} + e^x
# Differentiate once: 2x Phi_T + x^2 g - ... -> has x^2 g, x^3 g', x^2 e^{rx} g(x/2) etc.
# Eliminate Phi_T(x/2) by differentiating x^2 Phi_T(x) - ...: needs x^k * (g, e^{rx} g, g', e^{rx} g', gq, e^{rx} gq, gpq, e^{rx} gpq) for k=2..4!
# Even cleaner: test the exact 1st-order differential-dilation equation on x^2 * Phi_T directly? No, on g = D(Phi_T):
# Since Phi_T(x) = J(g)(x) + 1/2, D(Phi_T) is literally g, and Phi_T(x) satisfies an inhomogeneous dilation FEq,
# differentiating gives: x^2 g(x) + 2x Phi_T(x) - ...; eliminating Phi_T uses 2 derivatives -> 1st-order diff-dilation FEq with x^k up to k=4!
g_t = list(ops["D"](seeds["takagi_egf"]).coeffs[:46])
N_u = 45
gp_t = [g_t[n+1]*Fraction(n+1, 1) for n in range(N_u)]
gq_t = _dilate(g_t, Fraction(1, 2), N_u)
gpq_t = _dilate(gp_t, Fraction(1, 2), N_u)
er = get_exp(Fraction(1, 2), N_u)
e2r = get_exp(Fraction(1, 1), N_u)
# Multiply basis: (g, e^{rx}g, g', e^{rx}g', gq, e^{rx}gq, gpq, e^{rx}gpq) by x^2, x^3 (16 cols) + forcing 1, x, x^2, e^{rx}, x e^{rx}, x^2 e^{rx}, e^{2rx}, x e^{2rx}, x^2 e^{2rx} (9 cols) = 25 cols!
cols_t = []
for bs in (g_t[:N_u], _mul_series(er, g_t, N_u), gp_t, _mul_series(er, gp_t, N_u),
           gq_t, _mul_series(er, gq_t, N_u), gpq_t, _mul_series(er, gpq_t, N_u)):
    cols_t.append(_shift_x(bs, 2, N_u))
    cols_t.append(_shift_x(bs, 3, N_u))
for bs in ([Fraction(1 if n==0 else 0, 1) for n in range(N_u)], er, e2r):
    for k in (0, 1, 2):
        cols_t.append(_shift_x(bs, k, N_u))
fe_t = len(cols_t) + 4
rows_t = [[col[n] for col in cols_t] for n in range(fe_t)]
vt = fast_nullspace(rows_t, len(cols_t))
ok_t = vt is not None and any(x != 0 for x in vt[:8]) and all(
    sum(vt[j]*cols_t[j][n] for j in range(len(cols_t))) == 0 for n in range(fe_t, N_u)
)
print(f"[{'PASS' if ok_t else 'FAIL'}] Test 3b: D(takagi_egf) CLOSED by 1st-order inhomog diff-dilation FEq (q=1/2, e^(1/2x), validated on {N_u - fe_t} terms)")
