
from mpmath import mp, mpf, exp, log, identify
mp.dps = 40
def run(step, bstep, a0, b0, x, n):
    a, b = mpf(a0), (x if b0 == "x" else mpf(b0))
    for _ in range(n):
        a, b = step(a, b, x), bstep(a, b, x)
    return a
E = lambda a, h: a*(1+h)
half = lambda a, b, x: b/2
for b0 in (1, "x"):
    for x in (mpf(1), mpf(1)/2, mpf(2)):
        v = run(lambda a, b, x: E(a, x*b), half, 1, b0, x, 300)
        print("Euler halving b0=", b0, "x=", x, "identify:", identify(v), identify(v, ['log(2)']))
# closed forms
# b0=1: prod_{k>=0}(1 + x/2^k)
# b0=x: prod_{k>=0}(1 + x^2/2^k)
