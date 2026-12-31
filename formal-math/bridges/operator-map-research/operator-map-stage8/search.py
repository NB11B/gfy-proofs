"""Stage 8 search driver."""
import sys, time, json
from fractions import Fraction
import mpmath as mp
import sympy as sp
from catalog import *
from engine import *

LEVEL = int(sys.argv[1]) if len(sys.argv) > 1 else 0
ARITY = sys.argv[2] if len(sys.argv) > 2 else "unary"
MAXS = int(sys.argv[3]) if len(sys.argv) > 3 else 11
TIME_BUDGET = float(sys.argv[4]) if len(sys.argv) > 4 else 600

POINTS = [(mpf(p), None) for p in U_POINTS] if ARITY == "unary" else [(mpf(a), mpf(b)) for a, b in B_POINTS]

def signature(f):
    vals = []
    ok = 0
    for x, y in POINTS:
        try:
            v = f(x, y)
        except Exception:
            v = None
        r = rnd(v)
        if r is not None: ok += 1
        vals.append(r)
    if ok < 3: return None
    return tuple(vals)

# semantic classes: sig -> (size, tree, func, const_flag)
classes = {}
by_size = {}
op_classes = {}   # operator signature -> (size, tree, action, kindinfo)
op_by_size = {}

def deps_const(t):
    h = t[0]
    if h == "1": return True
    if h in ("x", "y"): return False
    if h in ("Jp", "Ja", "oexp"): return all(deps_const(c) for c in t[1:] if isinstance(c, tuple))
    return all(deps_const(c) for c in t[1:] if isinstance(c, tuple))

def add_class(t, f, s):
    sig = signature(f)
    if sig is None: return False
    if sig in classes: return False
    classes[sig] = (s, t, f)
    by_size.setdefault(s, []).append(sig)
    return True

def target_sigs():
    out = {}
    names = UNARY if ARITY == "unary" else BINARY
    for n in names:
        vals = []
        for x, y in POINTS:
            try:
                v = catalog_value(n, x, y)
            except Exception:
                v = None
            vals.append(rnd(v))
        out[n] = tuple(vals)
    return out

def match_targets(tsigs, found):
    for n, ts in tsigs.items():
        if n in found: continue
        # compare on points where target defined; require at least 3 defined points and all agree
        best = None
        for sig, (s, t, f) in classes.items():
            good = 0; bad = False
            for a, b in zip(sig, ts):
                if b is None: continue
                if a is None or a != b:
                    bad = True; break
                good += 1
            if not bad and good >= 3:
                best = (s, t)
                break
        if best:
            found[n] = best

def run():
    t0 = time.time()
    tsigs = target_sigs()
    found = {}
    # size 1
    add_class(("1",), safe(lambda x,y: mp.mpf(1)), 1)
    add_class(("x",), safe(lambda x,y: x), 1)
    if ARITY == "binary":
        add_class(("y",), safe(lambda x,y: y), 1)
    match_targets(tsigs, found)
    log = []
    for s in range(2, MAXS+1):
        if time.time() - t0 > TIME_BUDGET:
            log.append("time budget reached before size %d" % s); break
        new = []
        # arithmetic
        for kind in ("sub", "mul", "div"):
            for s1 in range(1, s-1):
                s2 = s - 1 - s1
                if s2 < 1: continue
                for a in by_size.get(s1, []):
                    for b in by_size.get(s2, []):
                        if kind == "mul" and show(classes[a][1]) > show(classes[b][1]):
                            continue
                        t = (kind, classes[a][1], classes[b][1])
                        f = binop(kind, classes[a][2], classes[b][2])
                        if add_class(t, f, s): new.append(t)
        if LEVEL >= 1:
            for a in by_size.get(s-1, []):
                t = ("J", classes[a][1])
                f = integ_J(classes[a][2])
                if add_class(t, f, s): new.append(t)
            # composition
            for s1 in range(1, s-1):
                s2 = s - 1 - s1
                for a in by_size.get(s1, []):
                    for b in by_size.get(s2, []):
                        t = ("comp", classes[a][1], classes[b][1])
                        f = comp(classes[a][2], classes[b][2])
                        if add_class(t, f, s): new.append(t)
        match_targets(tsigs, found)
        msg = "size %d: new classes %d, total %d, found %d, t=%ds" % (s, len(new), len(classes), len(found), time.time()-t0)
        print(msg, flush=True)
        log.append(msg)
        if len(found) == len(tsigs):
            break
    res = {"level": LEVEL, "arity": ARITY, "max_size": MAXS, "log": log,
           "found": {n: {"size": v[0], "expr": show(v[1])} for n, v in found.items()},
           "missing": [n for n in tsigs if n not in found]}
    json.dump(res, open("result_L%d_%s.json" % (LEVEL, ARITY), "w"), indent=1, ensure_ascii=False)
    print(json.dumps(res["found"], indent=1, ensure_ascii=False))
    print("missing", res["missing"])

if __name__ == "__main__":
    run()
