# Exact checks for the OpenAI N-body review. All arithmetic exact (ints / Fraction).
from fractions import Fraction as F

def word_of_index(n):
    # binary words numbered by length, then lexicographically; empty word = 0
    if n == 0:
        return ''
    L = 1
    while n >= (1 << (L + 1)) - 1:
        L += 1
    start = (1 << L) - 1
    return format(n - start, '0%db' % L)

def nu2(j):
    v = 0
    while j % 2 == 0:
        j //= 2
        v += 1
    return v

def band(z):
    a = abs(z)
    j = 1
    while not (a < 2 ** (2 ** (j + 1))):
        j += 1
    return j

def decode(z):
    if abs(z) < 4:
        return ''
    return word_of_index(nu2(band(z)))

print("== decoder table, Figure 1 of Paper IV: j -> nu2(j) -> word")
fig = {1: (0, ''), 2: (1, '0'), 3: (0, ''), 4: (2, '1'), 5: (0, ''), 6: (1, '0'), 7: (0, ''), 8: (3, '00')}
ok = True
for j, (v, w) in fig.items():
    got = (nu2(j), word_of_index(nu2(j)))
    ok &= got == (v, w)
    print(j, got, 'figure:', (v, w), 'OK' if got == (v, w) else 'MISMATCH')
print('figure table matches:', ok)
for z in [-16, 3, F(7, 2), 4, 15, 16, 255, 256, 2**16, -(2**16) - F(1, 3)]:
    print('decode(%s) = %r   band j = %s' % (z, decode(z), band(z) if abs(z) >= 4 else '-'))
print('band lower edges 2^(2^j), j=1..6:', [2 ** (2 ** j) for j in range(1, 7)], '(all integers, so floor|z| fixes the band)')

print("== every word recurs: bands with nu2(j) = n are j = 2^n (2k+1)")
for n in range(0, 6):
    js = [j for j in range(1, 2000) if nu2(j) == n]
    print(n, repr(word_of_index(n)), js[:6])

print("== share of bands carrying word index n, among all bands j >= 1 (exact)")
for n in range(0, 5):
    print(n, repr(word_of_index(n)), F(1, 2 ** (n + 1)))
# Kraft check over word indices: sum_n 2^{-(n+1)} = 1
print('sum over n of band shares =', sum(F(1, 2 ** (n + 1)) for n in range(0, 200)), '+ tail', F(1, 2 ** 200))

print()
print("== flux table (Paper I, introduction), exact exponents")
for name, a, b in [("Five, plane", 2, 2), ("Five, space", 1, 6), ("Six, space", 4, 3)]:
    print('%-12s flux ~ r^%d/V^%d ; speed at constant flux V ~ r^(%s)' % (name, a, b, F(a, b)))

print("== six spatial bodies: r = V^(4/5)")
te = F(4, 5) - 1
fe = 4 * F(4, 5) - 3
print('time per flight ~ V^(%s)  [paper: V^(-1/5)]' % te)
print('flux ~ V^(%s)           [paper: grows as V^(1/5)]' % fe)
# geometric speeds V_j = 32^j : ratio of consecutive flight times = 32^(-1/5) = 1/2
ratio = F(1, 2)
part = sum(ratio ** k for k in range(60))
print('remaining time / current flight, partial sum of 60 terms, ratio 1/2:', part)
print('limit of geometric sum 1/(1-1/2) =', 1 / (1 - ratio), ' (finite total time: explosion)')
print('D ~ r = V^(4/5), remaining time ~ V^(-1/5): D ~ (T-t)^(%s), power %s [table: explosive powers >= 3 in 3D, 6 bodies]' % (F(4, 5) / te, -(F(4, 5) / te)))

print("== five spatial bodies: r = V^9")
print('time per flight ~ V^(%d) [paper: V^8]; flux ~ V^(%d) [paper: V^3]' % (9 - 1, 9 - 6))
print('D ~ r = V^9, t ~ V^8: D ~ t^(%s) [paper: 9/8]' % F(9, 8))
ratio5 = F(1, 2)  # illustrative: V_j = 2^(j/8) gives consecutive times ratio 1/2 backward
part5 = sum(ratio5 ** k for k in range(60))
print('backward partial sum of flight times (ratio 1/2):', part5, '-> accumulated time ~ latest flight (factor', 1/(1-ratio5), ')')

print("== six planar bodies / seven bodies: not recomputed; table ranges recorded in review")
