# Jump/complement structure of the Paper IV ladder. Exact symbolic/finite checks.
import itertools

# states (h, c): h = jump level, c = 0 for Omega, 1 for 1 - Omega
J = lambda s: (s[0] + 1, s[1])
C = lambda s: (s[0], 1 - s[1])
def comp(*fs):  # apply right to left
    def g(s):
        for f in reversed(fs):
            s = f(s)
        return s
    return g

rows = ['(i) T>1', '(ii) F', '(iii) F, 0<u=v<inf', '(iv) F, u=4, v=inf', '(v) F, 4<u<5, u rational, v=inf']
enc = [(0, 0), (1, 0), (2, 1), (3, 1), (4, 0)]

print('Relations on states (h, c), checked on h = 0..20, c = 0,1:')
states = [(h, c) for h in range(21) for c in (0, 1)]
print('  C^2 = id:', all(comp(C, C)(s) == s for s in states))
print('  JC = CJ:', all(comp(J, C)(s) == comp(C, J)(s) for s in states))
print('  J fixes c, raises h by 1:', all(J(s) == (s[0] + 1, s[1]) for s in states))

print('\nLadder and the step operators:')
steps = []
for i in range(4):
    a, b = enc[i], enc[i + 1]
    op = 'J' if a[1] == b[1] else 'CJ'
    steps.append(op)
    got = (J if op == 'J' else comp(C, J))(a)
    print('  %s -> %s: %s applied to %s gives %s, target %s, %s' % (rows[i], rows[i + 1], op, a, got, b, 'OK' if got == b else 'MISMATCH'))
print('  step word:', ' , '.join(steps))

# cumulative word from rung (i)
cum = []
acc = []
for i, op in enumerate(steps):
    acc = [op] + acc
print('\nCumulative words from rung (i):')
word = []
for i in range(5):
    # word applied to (0,0)
    s = (0, 0)
    for op in reversed(word):
        s = J(s) if op == 'J' else comp(C, J)(s)
    # normal form
    nJ = sum(1 for op in word if op == 'J') + sum(1 for op in word if op == 'CJ')
    nC = sum(1 for op in word if op == 'CJ') % 2
    print('  rung %s: word %s ; normal form %sJ^%d ; state %s ; encoded %s ; %s' % (rows[i], ' '.join(word) if word else 'id', 'C' if nC else '', nJ, s, enc[i], 'OK' if s == enc[i] else 'MISMATCH'))
    if i < 4:
        word = [steps[i]] + word

print('\nMonoid <J, C>: normal forms C^e J^k, e in {0,1}, k >= 0 (isomorphic to N x Z/2)')
# enumerate words up to length 8 and reduce
def normal(word):
    k = sum(1 for x in word if x in ('J',))
    c = 0
    # simulate on (0,0)
    s = (0, 0)
    for x in reversed(word):
        s = J(s) if x == 'J' else C(s)
    return (s[1], s[0])
seen = {}
for L in range(0, 9):
    for w in itertools.product('JC', repeat=L):
        nf = normal(w)
        seen.setdefault(nf, []).append(''.join(w) or 'id')
print('  distinct elements from words of length <= 8:', len(seen))
print('  expected (k <= 8, e in {0,1}) with constraints: ', len([1 for (e, k) in seen]))
print('  classes sample:', {k: v[:4] for k, v in list(seen.items())[:6]})
# commutativity of monoid
print('  commutative: JC = CJ as above; J and C generate a commutative monoid.')

print('\nPolarity rule candidates from Paper IV:')
# rows and their event descriptions
# (iii) u=v finite (limit exists), (iv) u=4 atom, (v) u rational in (4,5)
# Rule R1: C applied when the target test is a Pi-type (closed / equality / universal) condition at that rung, not when Sigma.
# Encode each rung by the paper: 
# (i) survival: mu(T>1) = Omega^R : left-c.e. (Sigma_1 outcome)
# (ii) F: Omega^{R'} : left-c.e. in R'
# (iii) equal finite powers: 1 - Omega^{R''}
# (iv) atom u=4: 1 - Omega^{R^(3)}
# (v) rational u: Omega^{R^(4)}
pol = [c for h, c in enc]
print('  polarity sequence c_k:', pol)
print('  C applied at steps:', [i + 1 for i in range(4) if pol[i] != pol[i + 1]])
