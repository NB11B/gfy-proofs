import sys, json, time, gc
sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/analog-sat-stage9")
from fractions import Fraction as F
import ctds_exact as E

BASE = "/workspace/research/analog-sat-stage9/"

class Gap(Exception):
    pass

class DAG:
    def __init__(self):
        self.p = 0
        self.nodes = []  # (op,x,y)
        self.index = {}
        self.cache = {}
        self.created = 0

    def const(self, v):
        return self.mk(("c", F(v), None))

    def mk(self, key):
        if key in self.index:
            return self.index[key]
        op, x, y = key
        if op != "c":
            a, b = self.nodes[x], self.nodes[y] if op != "clip" else None
            if op == "+":
                if a == ("c", F(0), None): return y
                if b == ("c", F(0), None): return x
                if x > y: key = (op, y, x)
            elif op == "*":
                if a == ("c", F(0), None) or b == ("c", F(0), None): return self.const(0)
                if a == ("c", F(1), None): return y
                if b == ("c", F(1), None): return x
                if x > y: key = (op, y, x)
            elif op == "-":
                if x == y: return self.const(0)
                if b == ("c", F(0), None): return x
        i = len(self.nodes)
        self.nodes.append(key)
        self.index[key] = i
        self.created += 1
        return i

    def op(self, op, x, y=None):
        return self.mk((op, x, y))

    def compact(self, roots):
        keep = set()
        stack = list(roots)
        while stack:
            i = stack.pop()
            if i in keep: continue
            keep.add(i)
            op, x, y = self.nodes[i]
            if op != "c":
                stack.append(x)
                if op != "clip": stack.append(y)
        mapping = {}
        nodes = []
        for i in sorted(keep):
            op, x, y = self.nodes[i]
            if op == "clip": x = mapping[x]
            elif op != "c": x, y = mapping[x], mapping[y]
            mapping[i] = len(nodes)
            nodes.append((op, x, y))
        self.cache = {p: {mapping[i]: v for i, v in d.items() if i in mapping}
                      for p, d in self.cache.items()}
        self.nodes = nodes
        self.index = {k: i for i, k in enumerate(nodes)}
        return [mapping[i] for i in roots]

    def evaluate(self, p):
        D = 1 << p
        c = self.cache.setdefault(p, {})
        def rounded(lo, hi):
            return lo // D, -((-hi) // D)
        def point(v):
            q = v * D
            return q.numerator // q.denominator, -((-q.numerator) // q.denominator)
        nodes = self.nodes
        for i, (op, x, y) in enumerate(nodes):
            if i in c: continue
            if op == "c":
                c[i] = point(x); continue
            a, b = c[x]
            if op == "clip":
                c[i] = (max(-D, min(D, a)), max(-D, min(D, b))); continue
            u, v = c[y]
            if op == "+": r = (a+u, b+v)
            elif op == "-": r = (a-v, b-u)
            elif op == "*":
                products = (a*u, a*v, b*u, b*v)
                r = rounded(min(products), max(products))
            c[i] = r
        intervals = [(F(c[i][0], D), F(c[i][1], D)) for i in range(len(nodes))]
        return intervals

def deriv(g, n, var, c, s, a):
    zero, one = g.const(0), g.const(1)
    eighth = g.const(F(1, 8))
    ds = [zero] * n
    da = [zero] * len(var)
    add = lambda x,y: g.op("+",x,y)
    mul = lambda x,y: g.op("*",x,y)
    sub = lambda x,y: g.op("-",x,y)
    neg = lambda x: sub(zero,x)
    two = g.const(2)
    for j in range(len(var)):
        v, cc = var[j], c[j]
        f = [sub(one, s[v[q]] if cc[q] > 0 else neg(s[v[q]])) for q in range(3)]
        pairs = [mul(f[1],f[2]), mul(f[2],f[0]), mul(f[0],f[1])]
        K = mul(mul(pairs[1], f[1]), eighth)
        aK = mul(a[j], K)
        da[j] = aK
        if g.nodes[K] == ("c", F(0), None):
            continue
        for q in range(3):
            term = mul(mul(mul(two, a[j]), mul(pairs[q], eighth)), K)
            if cc[q] < 0: term = neg(term)
            ds[v[q]] = add(ds[v[q]], term)
    return ds, da

PRECISIONS = [32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]
NODE_CAP = 3000000

def run(n, clauses, seed, h=F(1), method="euler", max_steps=60, time_cap=30, verify=False):
    start = time.time()
    g = DAG()
    var, c = E.build(n, clauses)
    s = [g.const(v) for v in E.lcg_initial(n, seed)]
    a = [g.const(1)] * len(var)
    H = g.const(h)
    P = 32
    steps = 0
    exact_checks = 0
    bound_checks = 0
    es = ea = None
    if verify:
        es = E.lcg_initial(n, seed)
        ea = [F(1)] * len(var)
    trace = []
    status = "running"

    def bounds_and_signs():
        nonlocal P
        for p in PRECISIONS:
            if p < P: continue
            iv = g.evaluate(p)
            signs = []
            for j in s:
                lo, hi = iv[j]
                nd = g.nodes[j]
                if nd == ("c", F(0), None): signs.append(True)
                elif lo >= 0: signs.append(True)
                elif hi < 0: signs.append(False)
                else: signs.append(None)
            P = p
            # Early steps: discard low precision restrictions? no.
            if all(x is not None for x in signs):
                g.cache = {p: g.cache[p]}
                return iv, signs
            # A clause can be certified without knowing every variable.
            if steps > 0 and certified(signs):
                g.cache = {p: g.cache[p]}
                return iv, signs
        raise Gap()

    def certified(signs):
        return all(any(signs[var[j][q]] is (c[j][q] > 0) for q in range(3))
                   for j in range(len(var)))

    try:
        while True:
            iv, signs = bounds_and_signs()
            if verify and steps > 0:
                exact = es + ea
                mx = max(E.bits(v) for v in exact)
            ok = certified(signs)
            if verify:
                for j, v in zip(s+a, es+ea):
                    lo, hi = iv[j]
                    assert lo <= v <= hi, (n, seed, steps, "bound mismatch")
                    bound_checks += 1
                for j in range(n):
                    if signs[j] is not None:
                        assert signs[j] == (es[j] >= 0)
                exact_checks += 1
            live = sum(1 for _ in g.nodes)
            trace.append(dict(step=steps, live_nodes=live, precision=P,
                              unknown_signs=sum(x is None for x in signs),
                              t=round(time.time()-start, 3),
                              pattern="".join("?" if x is None else ("+" if x else "-") for x in signs)))
            if ok:
                assignment = [True if x is True else False for x in signs]
                assert all(any(assignment[var[j][q]] == (c[j][q] > 0) for q in range(3))
                           for j in range(len(var)))
                status = "solved"; break
            if steps >= max_steps:
                status = "max_steps"; break
            if time.time() - start > time_cap:
                status = "time_cap"; break
            if len(g.nodes) > NODE_CAP:
                status = "node_cap"; break

            ds, da = deriv(g, n, var, c, s, a)
            add = lambda x,y: g.op("+",x,y)
            mul = lambda x,y: g.op("*",x,y)
            clip = lambda x: g.op("clip",x)
            if method == "euler":
                s2 = [clip(add(s[i], mul(H, ds[i]))) for i in range(n)]
                a2 = [add(a[j], mul(H, da[j])) for j in range(len(var))]
            else:
                sp = [clip(add(s[i], mul(H, ds[i]))) for i in range(n)]
                ap = [add(a[j], mul(H, da[j])) for j in range(len(var))]
                dsp, dap = deriv(g, n, var, c, sp, ap)
                half = mul(H, g.const(F(1,2)))
                s2 = [clip(add(s[i], mul(half, add(ds[i],dsp[i])))) for i in range(n)]
                a2 = [add(a[j], mul(half, add(da[j],dap[j]))) for j in range(len(var))]

            if verify:
                eds, eda = E.deriv(n, var, c, es, ea)
                clp = lambda v: max(F(-1), min(F(1), v))
                if method == "euler":
                    es = [clp(es[i] + h*eds[i]) for i in range(n)]
                    ea = [ea[j] + h*eda[j] for j in range(len(var))]
                else:
                    esp = [clp(es[i] + h*eds[i]) for i in range(n)]
                    eap = [ea[j] + h*eda[j] for j in range(len(var))]
                    edsp, edap = E.deriv(n, var, c, esp, eap)
                    es = [clp(es[i] + h*(eds[i]+edsp[i])/2) for i in range(n)]
                    ea = [ea[j] + h*(eda[j]+edap[j])/2 for j in range(len(var))]
            Hconst = h
            r = g.compact(s2+a2+[g.const(Hconst), g.const(0), g.const(1)])
            s, a = r[:n], r[n:n+len(var)]
            H = r[-3]
            steps += 1
    except Gap:
        status = "precision_cap"

    return dict(status=status, steps=steps, precision=P,
                created_nodes=g.created, live_nodes=len(g.nodes),
                exact_checked_states=exact_checks, bound_checks=bound_checks,
                trace=trace)
