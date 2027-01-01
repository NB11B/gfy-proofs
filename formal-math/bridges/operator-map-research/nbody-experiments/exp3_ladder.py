# Experiment 3: jump ladder versus a single fixed meta-operator.
# Paper IV Thm 1.3 rows (N >= 6): (i) Omega^R, (ii) Omega^{R'}, (iii) 1 - Omega^{R''},
# (iv) 1 - Omega^{R^(3)}, (v) Omega^{R^(4)}.
rows = ['(i)', '(ii)', '(iii)', '(iv)', '(v)']
enc = [(0, 0), (1, 0), (2, 1), (3, 1), (4, 0)]
print('encoding:', list(zip(rows, enc)))
steps = [(enc[i], enc[i + 1]) for i in range(4)]
print('P3a: jump increments:', [b[0] - a[0] for a, b in steps], 'all +1:', all(b[0] - a[0] == 1 for a, b in steps))
J = lambda s: (s[0] + 1, s[1])
Jc = lambda s: (s[0] + 1, 1 - s[1])
fitJ = [J(a) == b for a, b in steps]
fitJc = [Jc(a) == b for a, b in steps]
print('P3b: J(h,c)=(h+1,c) fits steps:', fitJ, ' Jc(h,c)=(h+1,1-c) fits steps:', fitJc)
# is the successor a function of c alone (plus h+1)? check consistency of c -> c'
from collections import defaultdict
m = defaultdict(set)
for a, b in steps: m[a[1]].add(b[1])
print('  c -> c\' relation:', dict(m), ' functional:', all(len(v) == 1 for v in m.values()))
# any map of the form (h,c)->(h+1,g(h,c)) fits trivially; the claim is a SINGLE fixed rule independent of step.
print('  complement flips at steps:', [rows[i + 1] for i, (a, b) in enumerate(steps) if a[1] != b[1]])
print('\nP3d: Thm 1.43, h = n + kappa, kappa = 1 complete, 2 explosive')
for kappa, name in [(1, 'complete'), (2, 'explosive')]:
    hs = [n + kappa for n in range(1, 7)]
    print('  %s row: h(n) for n=1..6 = %s; increments %s' % (name, hs, [hs[i + 1] - hs[i] for i in range(5)]))
