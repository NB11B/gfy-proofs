"""Driver for L2/L3 bounded enumeration.

Operator grammar:
  L2: O ::= Jp(k) [written J^k, size 2k-1: k copies of J joined by k-1 composition nodes]
            | scale(c, O) | oadd(O,O) | osub(O,O)
      c is a constant expression (no x, no y) of the same level.
      E ::= ... | Fix(E, O)
  L3: O ::= ... | ocomp(O,O) | Ja(p,q) [size 1+p+q] | oexp(c) [e^(cJ), size 1+size(c)] | Res(O) [(I-O)^{-1}]
      E ::= ... | app(O, E)
  Jp(k) is encoded as k, and its size is k (unary count of J factors; the k-1 compositions are not charged extra).
  This is stated in SUMMARY.md.
"""
import sys, time, json
import sympy as sp
from catalog import *
from engine import size, show
import search_bounded as B
from search_bounded import X, Y, W, classes, by_size, add_class, match_targets, target_sigs

LEVEL = B.LEVEL; ARITY = B.ARITY; MAXS = B.MAXS; TIME_BUDGET = B.TIME_BUDGET

# operator classes: key -> (size, tree, desc)
ops = {}
ops_by_size = {}

def op_size(t):
    h = t[0]
    if h == "Jp": return 2*t[1] - 1
    if h == "Ja": return 1 + t[1] + t[2]
    if h == "oexp": return 1 + size(t[1])
    return 1 + sum(op_size(c) if isinstance(c, tuple) and c[0] in OPHEADS else size(c) for c in t[1:])

OPHEADS = {"Jp","Ja","oexp","scale","oadd","osub","ocomp","Res"}

def desc_of(t, const_expr):
    h = t[0]
    if h == "Jp": return ("sum", [(sp.Integer(1), "int", t[1])])
    if h == "Ja": return ("sum", [(sp.Integer(1), "frac", (t[1], t[2]))])
    if h == "oexp": return ("exp", const_expr[t[1]])
    if h == "scale":
        c = const_expr[t[1]]
        d = desc_of(t[2], const_expr)
        return scale(c, d)
    if h in ("oadd", "osub"):
        return addo(desc_of(t[1], const_expr), desc_of(t[2], const_expr), -1 if h == "osub" else 1)
    if h == "ocomp":
        return ("comp", desc_of(t[1], const_expr), desc_of(t[2], const_expr))
    if h == "Res":
        return ("res", desc_of(t[1], const_expr))
    raise ValueError(h)

def scale(c, d):
    if d[0] == "sum":
        return ("sum", [(c*cc, k, p) for cc, k, p in d[1]])
    return ("scale", c, d)

def addo(a, b, s):
    if a[0] == "sum" and b[0] == "sum":
        return ("sum", list(a[1]) + [(s*cc, k, p) for cc, k, p in b[1]])
    return ("lin", a, b, s)

# extend application for scale/lin wrappers
_orig_apply = B.op_apply_symbolic
def op_apply_symbolic(desc, g):
    if desc[0] == "scale":
        inner = op_apply_symbolic(desc[2], g)
        return None if inner is None else desc[1] * inner
    if desc[0] == "lin":
        a = op_apply_symbolic(desc[1], g); b = op_apply_symbolic(desc[2], g)
        if a is None or b is None: return None
        return a + desc[3]*b
    if desc[0] == "res":
        A = desc[1]
        if A[0] == "sum" and all(k == "int" for _, k, _ in A[1]):
            return B.resolvent_sum(A, g)
        return resolvent_neumann(A, g)
    if desc[0] == "comp":
        inner = op_apply_symbolic(desc[2], g)
        if inner is None: return None
        return op_apply_symbolic(desc[1], inner)
    return _orig_apply(desc, g)
B.op_apply_symbolic = op_apply_symbolic

def resolvent_neumann(A, g, terms=14):
    # (I-A)^{-1} g = sum_{n>=0} A^n g, truncated; then try to identify closed form via sympy if polynomial
    total = g
    cur = g
    for n in range(terms):
        cur = op_apply_symbolic(A, cur)
        if cur is None: return None
        total = total + cur
    # If the tail is negligible relative to target matching, numeric signature of truncated series may be off.
    # Try closed form only if A is simple; otherwise return truncated series marked? 
    # Return None to avoid false matches from truncation.
    return None

def const_map():
    m = {}
    for sig, (s, t, e) in classes.items():
        if not (e.has(X) or e.has(Y)):
            m[t] = e
    return m

def add_op(t, s, const_expr):
    try:
        d = desc_of(t, const_expr)
    except Exception:
        return
    key = repr(t)
    if key in ops: return
    ops[key] = (s, t, d)
    ops_by_size.setdefault(s, []).append(key)

def gen_ops(s, const_expr):
    # Jp(k) size k
    if LEVEL >= 2 and s % 2 == 1 and 1 <= (s + 1)//2 <= 4:
        add_op(("Jp", (s + 1)//2), s, const_expr)
    if LEVEL >= 3:
        for q in range(1, 5):
            for p in range(1, 3*q + 1):
                if 1 + p + q == s and sp.Rational(p, q).q != 1:
                    add_op(("Ja", p, q), s, const_expr)
        # oexp(c): size 1 + size(c)
        for sig, (cs, t, e) in list(classes.items()):
            if cs == s - 1 and not (e.has(X) or e.has(Y)):
                add_op(("oexp", t), s, const_expr)
    if LEVEL >= 2:
        # scale(c, O): 1 + size(c) + size(O)
        for csz in range(1, s-1):
            osz = s - 1 - csz
            for sig, (ss, t, e) in list(classes.items()):
                if ss != csz or e.has(X) or e.has(Y): continue
                for ok in list(ops_by_size.get(osz, [])):
                    add_op(("scale", t, ops[ok][1]), s, const_expr)
        for h in ("oadd", "osub") + (("ocomp",) if LEVEL >= 3 else ()):
            for s1 in range(1, s-1):
                s2 = s - 1 - s1
                for a in list(ops_by_size.get(s1, [])):
                    for b in list(ops_by_size.get(s2, [])):
                        add_op((h, ops[a][1], ops[b][1]), s, const_expr)
    if LEVEL >= 3:
        for ok in list(ops_by_size.get(s-1, [])):
            add_op(("Res", ops[ok][1]), s, const_expr)

def run():
    t0 = time.time()
    tsigs = target_sigs(); found = {}
    add_class(("1",), sp.Integer(1), 1)
    add_class(("x",), X, 1)
    if ARITY == "binary": add_class(("y",), Y, 1)
    match_targets(tsigs, found)
    log = []; reached = 1
    for s in range(2, MAXS+1):
        if time.time() - t0 > TIME_BUDGET:
            log.append("time budget reached before size %d" % s); break
        n0 = len(classes)
        for kind in ("sub", "mul", "div"):
            for s1 in range(1, s-1):
                s2 = s-1-s1
                for a in list(by_size.get(s1, [])):
                    for b in list(by_size.get(s2, [])):
                        ea, eb = classes[a][2], classes[b][2]
                        ta, tb = classes[a][1], classes[b][1]
                        if kind == "mul" and repr(ta) > repr(tb): continue
                        if kind == "sub": e = ea - eb
                        elif kind == "mul": e = ea * eb
                        else:
                            if eb == 0: continue
                            e = ea / eb
                        add_class((kind, ta, tb), e, s)
        if LEVEL >= 1:
            for a in list(by_size.get(s-1, [])):
                res = W.call(("J", classes[a][2]))
                if res is None: continue
                add_class(("J", classes[a][1]), res[0], s, res[1])
            for s1 in range(1, s-1):
                s2 = s-1-s1
                for a in list(by_size.get(s1, [])):
                    for b in list(by_size.get(s2, [])):
                        e = classes[a][2].subs(X, classes[b][2])
                        add_class(("comp", classes[a][1], classes[b][1]), e, s)
        if LEVEL >= 2:
            ce = const_map()
            gen_ops(s, ce)
            # Fix(g, O): size 1 + size(g) + size(O)
            for gs in range(1, s-1):
                osz = s - 1 - gs
                for gsig in list(by_size.get(gs, [])):
                    for ok in list(ops_by_size.get(osz, [])):
                        g = classes[gsig][2]
                        d = ops[ok][2]
                        res = W.call(("FIX", g, d), limit=max(B.CALL_LIMIT, 4))
                        if res is None or res[0] is None: continue
                        add_class(("Fix", classes[gsig][1], ops[ok][1]), res[0], s, res[1])
        if LEVEL >= 3:
            # app(O, E): size 1 + size(O) + size(E)
            for osz in range(1, s-1):
                esz = s - 1 - osz
                for ok in list(ops_by_size.get(osz, [])):
                    for esig in list(by_size.get(esz, [])):
                        res = W.call(("APP", ops[ok][2], classes[esig][2]), limit=max(B.CALL_LIMIT, 4))
                        if res is None or res[0] is None: continue
                        add_class(("app", ops[ok][1], classes[esig][1]), res[0], s, res[1])
        reached = s
        match_targets(tsigs, found)
        msg = "size %d: new classes %d, total %d, ops %d, found %d, timeouts %d, t=%ds" % (s, len(classes)-n0, len(classes), len(ops), len(found), W.timeouts, time.time()-t0)
        print(msg, flush=True); log.append(msg)
    res = {"level": LEVEL, "arity": ARITY, "reached_size": reached, "log": log,
           "found": {n: {"size": v[0], "expr": show(v[1]), "tree": repr(v[1])} for n, v in found.items()},
           "missing": [n for n in tsigs if n not in found], "timeouts": W.timeouts,
           "per_call_limit_s": B.CALL_LIMIT}
    json.dump(res, open("result_L%d_%s.json" % (LEVEL, ARITY), "w"), indent=1, ensure_ascii=False)
    print(json.dumps(res["found"], indent=1, ensure_ascii=False)); print("missing", res["missing"])

if __name__ == "__main__":
    run()
