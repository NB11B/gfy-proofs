# Flux relation: exact symbolic regions in (d, N). Exact arithmetic only.
from sympy import symbols, Rational, simplify, factor, limit, oo, solve, Eq

d, N, p = symbols('d N p', positive=True)
q = d * (d - 1) / 2
f = d * (N - 1) - 1 - q
k = d * (N - 4) - q + 1
print('q =', q)
print('f =', factor(f), '   k_d =', factor(k))
# flux V^-f L^k with L = r V^2: r^k V^(2k - f)
print('flux in (r, V): r^(k_d) V^(2 k_d - f) =', 'r^(%s) V^(%s)' % (factor(k), factor(2 * k - f)))
# with L = V^p: flux ~ V^(p k - f); grows iff p > f/k when k > 0
ps = simplify(f / k)
print('p_* = f/k_d =', factor(ps))
for dd in (2, 3):
    print('  d=%d: k_d = %s ; p_* = %s' % (dd, factor(k.subs(d, dd)), factor(ps.subs(d, dd))))
# where k_d > 0
for dd in (2, 3):
    kk = k.subs(d, dd)
    print('  d=%d: k_d > 0 for N >' % dd, solve(kk, N)[0], '(k_d at N=4,5:', kk.subs(N, 4), kk.subs(N, 5), ')')
# p_* < 3 boundary
for dd in (2, 3):
    expr = (ps - 3).subs(d, dd)
    print('  d=%d: p_* - 3 = %s ; p_* < 3 for N >' % (dd, factor(expr)), solve(Eq(ps.subs(d, dd), 3), N))
# p_* < 2 boundary (lower schedule bound p > 2 becomes active)
for dd in (2, 3):
    print('  d=%d: p_* < 2 for N >' % dd, solve(Eq(ps.subs(d, dd), 2), N))

print()
print('gamma ranges (open), lower admissible p = max(2, p_*) for explosive, max(3, p_*) for superhyperbolic')
def row(NN, dd):
    kk = k.subs({d: dd, N: NN}); ff = f.subs({d: dd, N: NN})
    if kk <= 0:
        return 'k_d = %s <= 0: no growing-flux schedule' % kk
    psv = Rational(ff, kk)
    # superhyperbolic p > max(3, p_*), gamma = (p-2)/(p-3): p->inf gamma->1; p->lo gamma -> (lo-2)/(lo-3) if lo>3 else inf
    lo_s = max(Rational(3), psv)
    hi_s = limit((p - 2) / (p - 3), p, lo_s, '+') if lo_s > 3 else oo
    s = '(1, %s)' % hi_s
    if psv < 3:
        lo_e = max(Rational(2), psv)
        lo_g = (lo_e - 2) / (3 - lo_e)
        e = '(%s, oo)' % lo_g
    else:
        e = 'empty'
    return 'k_d=%s p_*=%s superhyp gamma in %s ; explosive gamma in %s' % (kk, psv, s, e)
for NN in range(2, 13):
    for dd in (2, 3):
        print('  N=%2d d=%d: %s' % (NN, dd, row(NN, dd)))

print()
print('closed forms of endpoint powers:')
# explosive lower endpoint when 2 <= p_* < 3: gamma = (p_*-2)/(3-p_*); when p_* < 2: 0
for dd in (2, 3):
    g = simplify((ps - 2) / (3 - ps)).subs(d, dd)
    print('  d=%d: (p_*-2)/(3-p_*) = %s' % (dd, factor(g)))
# superhyperbolic upper endpoint when p_* > 3: (p_*-2)/(p_*-3)
for dd in (2, 3):
    g = simplify((ps - 2) / (ps - 3)).subs(d, dd)
    print('  d=%d: (p_*-2)/(p_*-3) = %s' % (dd, factor(g)))
