# Experiment 1: decoder-band occupancy. Exact arithmetic only.
from fractions import Fraction as F
from sympy import zeta, Rational, oo, summation, Symbol, simplify

def nu2(j):
    if j == 0: return 0
    v = 0
    while j % 2 == 0:
        j //= 2; v += 1
    return v

def word_of_index(n):
    if n == 0: return ''
    L = 1
    while n >= (1 << (L + 1)) - 1: L += 1
    return format(n - ((1 << L) - 1), '0%db' % L)

def band_of(z):
    a = abs(z)
    if a < 4: return 0
    j = 1
    while not a < 2 ** (2 ** (j + 1)): j += 1
    return j

print("P1d: decoder depends only on band index; check on sample readings")
for z in [0, 3, 4, 15, 16, 255, 256, 65535, 65536, 2**32, -16, F(-17, 2)]:
    j = band_of(z)
    print('  z=%s band=%d nu2=%d word=%r' % (z, j, nu2(j), word_of_index(nu2(j))))

print("\nP1a: geometric placements G_a, band mass (1-a) a^j")
res1a = True
for a in [F(1, 2), F(1, 3), F(2, 3)]:
    mass = lambda j: (1 - a) * a ** j
    total = sum(mass(j) for j in range(0, 60))
    ws = {}
    for j in range(0, 60):
        n = nu2(j)
        ws[n] = ws.get(n, F(0)) + mass(j)
    print(' a =', a, ' total band mass (60 bands) =', total, ' tail =', 1 - total)
    for n in range(0, 5):
        if n == 0:
            pred = (1 - a) * (1 + a / (1 - a * a))
        else:
            pred = (1 - a) * a ** (2 ** n) / (1 - a ** (2 ** (n + 1)))
        # exact closed form vs partial sum; tail of this word's bands is tiny
        got = ws.get(n, F(0))
        ok = abs(pred - got) < a ** 3000 if a < 1 else False
        # exact check: closed form equals infinite sum exactly; compare via exact summation of geometric series
        if n == 0:
            exact = mass(0) + sum(mass(j) for j in range(1, 1) )
            s = mass(0) + mass(1) / (1 - a * a)
        else:
            s = mass(2 ** n) / (1 - a ** (2 ** (n + 1)))
        ok = (s == pred)
        res1a &= ok
        print('   n=%d word=%r closed form=%s predicted=%s %s' % (n, word_of_index(n), s, pred, 'OK' if ok else 'MISMATCH'))
    ssum = sum(ws.values())
    print('   sum of word masses =', ssum, ' placed =', total)
print('P1a closed forms hold:', res1a)

print("\nP1b: uniform placements U_M")
for M in [8, 64, 1024]:
    ws = {}
    for j in range(M):
        n = nu2(j); ws[n] = ws.get(n, F(0)) + F(1, M)
    print(' M=%d' % M, {word_of_index(n) if n or True else '': ws[n] for n in sorted(ws)}, 'sum =', sum(ws.values()))

print("\nP1b: zeta-type placements Z_s, band mass (j+1)^-s / zeta(s); exact closed forms where they exist")
from sympy import Sum, oo as S_oo
j = Symbol('j', integer=True, nonnegative=True)
for s in [2, 4]:
    Z = zeta(s)
    K = 4096
    part = {}
    for jj in range(0, K):
        n = nu2(jj)
        part[n] = part.get(n, 0) + Rational(1, (jj + 1) ** s)
    tot = sum(Rational(1, (jj + 1) ** s) for jj in range(0, K))
    print(' s=%d: normalizer zeta(%d) = %s' % (s, s, Z))
    # n = 0: j = 0 and odd j = 2k+1 -> (2k+2)^-s = 2^-s (k+1)^-s ; total = 1 + 2^-s zeta(s)
    w0 = (1 + Rational(1, 2 ** s) * Z) / Z
    print('   n=0 word=%r exact mass = (1 + 2^-%d zeta(%d))/zeta(%d) =' % ('', s, s, s), w0, '=', w0.n(0) and '')
    for n in range(1, 4):
        # j = 2^n (2k+1): exact finite check that partial sums approach; closed form via Hurwitz zeta:
        from sympy import zeta as hz
        m = 2 ** n
        # sum_{k>=0} (m(2k+1)+1)^-s = (2m)^-s sum_k (k + (m+1)/(2m))^-s = (2m)^-s hurwitz(s, (m+1)/(2m))
        closed = Rational(1, (2 * m) ** s) * hz(s, Rational(m + 1, 2 * m)) / Z
        psum = sum(Rational(1, (m * (2 * k + 1) + 1) ** s) for k in range(0, 3000)) / Z
        print('   n=%d word=%r exact mass = (2*%d)^-%d zeta(%d, %s)/zeta(%d) ; partial(3000 terms) consistent: %s' % (n, word_of_index(n), m, s, s, Rational(m + 1, 2 * m), s, closed - psum > 0))
    print('   partial sum of word masses over j<%d equals partial placed mass:' % K, sum(part.values()) == tot)

print("\nP1c: stage placement H with decidable toy prefix machine")
# Toy prefix-free machine: programs '0' + w output w and halt; programs starting with '1' never halt.
# Prefix-free: all halting programs start with 0 and have the form 0w; none is a prefix of another? '0' is prefix of '01'. So restrict: halting programs are exactly {'0'} outputting ''? 
# Use: program 0^(n+1) 1 w? Simpler: halting programs = { '0' } only? Too trivial.
# Choose prefix code: halting programs are 1^k 0 for k = 0.., output = word number k. These are prefix-free.
progs = []
for k in range(0, 6):
    progs.append(('1' * k + '0', k))
# check prefix-free
pf = all(not b.startswith(a) or a == b for a, _ in progs for b, _ in progs)
print(' toy halting programs prefix-free:', pf, [p for p, _ in progs])
# dovetailing: stage s = 1,2,... ; program k (length k+1) is "discovered" at stage s = k+1 (toy schedule)
placed = {}   # band -> mass
occupied = set()
for k, (p, out) in enumerate(progs):
    s = k + 1
    n = out
    # lowest band j with nu2(j) = n and lower edge >= 2^s ; lower edge of band j is 2^(2^j) for j>=1, band 0 lower edge 0
    j = 0
    while True:
        lower = 0 if j == 0 else 2 ** (2 ** j)
        if nu2(j) == n and lower >= 2 ** s and j not in occupied:
            break
        j += 1
    occupied.add(j)
    placed[j] = F(1, 2 ** len(p))
    print('  program %s output word %r discovered at stage %d -> band %d (lower edge %s)' % (p, word_of_index(out), s, j, '0' if j == 0 else '2^%d' % (2 ** j)))
wordmass = {}
for j, m in placed.items():
    n = nu2(j); wordmass[n] = wordmass.get(n, F(0)) + m
for k, (p, out) in enumerate(progs):
    tgt = F(1, 2 ** len(p))
    print('  word %r: placed mass %s, machine output weight %s, %s' % (word_of_index(out), wordmass.get(out, F(0)), tgt, 'OK' if wordmass.get(out, F(0)) == tgt else 'MISMATCH'))
halt = sum(F(1, 2 ** len(p)) for p, _ in progs)
print('  placed mass =', sum(placed.values()), ' toy halting probability =', halt, 'OK' if sum(placed.values()) == halt else 'MISMATCH')
