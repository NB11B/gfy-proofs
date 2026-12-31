"""Stage 9: analog SAT flow cost scaling. Exploratory, numerical, size-limited.
Common utilities: instance generation, DPLL baseline."""
import random, math
from fractions import Fraction

def gen_instance(n, seed, ratio=Fraction(17, 4)):
    rng = random.Random(seed)
    m = int(round(float(ratio) * n))
    clauses = []
    seen = set()
    while len(clauses) < m:
        vs = rng.sample(range(n), 3)
        lits = tuple(sorted((v + 1) * rng.choice((1, -1)) for v in vs))
        key = frozenset(lits)
        if key in seen and len(seen) < 8 * (n*(n-1)*(n-2)//6):
            continue
        seen.add(key)
        clauses.append(lits)
    return clauses

def satisfied(clauses, assign):
    # assign: list of +-1 indexed by var-1
    for c in clauses:
        if not any((assign[abs(l) - 1] > 0) == (l > 0) for l in c):
            return False
    return True

class DPLL:
    """Plain DPLL with unit propagation, fixed variable order (first unassigned),
    try True first. Counts decisions, conflicts (failed leaves / contradictions),
    unit propagations, and node visits."""
    def __init__(self, n, clauses):
        self.n = n
        self.clauses = clauses
        self.decisions = 0
        self.conflicts = 0
        self.units = 0
        self.nodes = 0

    def solve(self):
        res = self._rec([0] * self.n)
        return res

    def _propagate(self, a):
        trail = []
        changed = True
        while changed:
            changed = False
            for c in self.clauses:
                unassigned = None
                cnt = 0
                sat = False
                for l in c:
                    v = a[abs(l) - 1]
                    if v == 0:
                        cnt += 1
                        unassigned = l
                    elif (v > 0) == (l > 0):
                        sat = True
                        break
                if sat:
                    continue
                if cnt == 0:
                    self.conflicts += 1
                    return None, trail
                if cnt == 1:
                    a[abs(unassigned) - 1] = 1 if unassigned > 0 else -1
                    trail.append(abs(unassigned) - 1)
                    self.units += 1
                    changed = True
        return True, trail

    def _rec(self, a):
        self.nodes += 1
        a = a[:]
        ok, trail = self._propagate(a)
        if ok is None:
            return None
        try:
            i = a.index(0)
        except ValueError:
            return a
        for val in (1, -1):
            self.decisions += 1
            b = a[:]
            b[i] = val
            r = self._rec(b)
            if r is not None:
                return r
        return None

def dpll_stats(n, clauses):
    d = DPLL(n, clauses)
    sol = d.solve()
    return dict(sat=sol is not None, decisions=d.decisions, conflicts=d.conflicts,
                units=d.units, nodes=d.nodes, solution=sol)
