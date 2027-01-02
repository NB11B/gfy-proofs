
import sympy as sp

# 1. Simplify R15 in (x, Y) where Y = 2y + x + 1, Y^2 = 4x^3 + 5x^2 - 38x - 39
x, y, Y = sp.symbols('x y Y')
Q15 = 4*x**3 + 5*x**2 - 38*x - 39
# y = (Y - x - 1)/2
num = (-x**4 - 11*x**3 - 17*x**2 - 41*x + 47) + (-3*x**2 + 14*x + 44)*(Y - x - 1)/2
den = 2*(x**3 + 5*x**2 + 16*x + 12 + (4*x + 4)*(Y - x - 1)/2)
num = sp.expand(2*num)
den = sp.expand(2*den)
# Collect in Y
n0 = sp.expand(num.subs(Y, 0))
n1 = sp.expand(sp.diff(num, Y))
d0 = sp.expand(den.subs(Y, 0))
d1 = sp.expand(sp.diff(den, Y))
# Rationalize denominator: multiply by d0 - d1*Y
new_n0 = sp.expand(n0*d0 - n1*d1*Q15)
new_n1 = sp.expand(n1*d0 - n0*d1)
new_d = sp.expand(d0**2 - d1**2 * Q15)
g = sp.gcd(sp.gcd(new_n0, new_n1), new_d)
r15_0 = sp.cancel(new_n0 / new_d)
r15_1 = sp.cancel(new_n1 / new_d)
print("R15 in K15 = Q(x)[Y]/(Y^2 - Q15):")
print("  r0 =", sp.factor(r15_0))
print("  r1 =", sp.factor(r15_1))
print("  Q15 =", sp.factor(Q15))
# Check 15a1 torsion points (x = -2, -1, 3, 8, ...):
for xv in [-2, -1, 3, 8, -13/4]:
    val = Q15.subs(x, sp.Rational(xv) if isinstance(xv, int) else sp.Rational(-13,4))
    print(f"  Q15({xv}) = {val}")

# 2. Check E6(tau)/f11^3 on X0(11) to see if its zeros match the degree-6 factor in E2(tau) ODE!
# Recall E6^2 = E4^3 - 1728 Delta, or compute directly from E4/f11^2? Better: check from q-series!
