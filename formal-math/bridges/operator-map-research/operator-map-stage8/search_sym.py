"""Stage 8 search driver, symbolic version (L0, L1; L2/L3 added in search2)."""
import sys, time, json, signal
import sympy as sp
import mpmath as mp
from catalog import *
from engine import size, show
from symbolic import X, Y, T

LEVEL = int(sys.argv[1]); ARITY = sys.argv[2]; MAXS = int(sys.argv[3]); TIME_BUDGET = float(sys.argv[4])
mp.mp.dps = 25
POINTS = [(mpf(p), None) for p in U_POINTS] if ARITY == "unary" else [(mpf(a), mpf(b)) for a, b in B_POINTS]

class TO(Exception): pass
def _h(sig, frm): raise TO()
signal.signal(signal.SIGALRM, _h)
LIMIT = float(sys.argv[5]) if len(sys.argv) > 5 else 2.0
TIMEOUTS = [0]

classes = {}
by_size = {}

def numeric_sig(e):
    signal.setitimer(signal.ITIMER_REAL, LIMIT)
    try:
        return _numeric_sig(e)
    except TO:
        TIMEOUTS[0] += 1
        return None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

def _numeric_sig(e):
    if e is None: return None
    if e.has(sp.Integral) or e.has(sp.oo, -sp.oo, sp.zoo, sp.nan):
        # try to evaluate integrals numerically later; for now flag
        if e.has(sp.oo, -sp.oo, sp.zoo, sp.nan) and not e.has(sp.Integral):
            return None
    try:
        f = sp.lambdify((X, Y), e, modules="mpmath")
    except Exception:
        return None
    vals = []; ok = 0
    for x, y in POINTS:
        try:
            v = f(x, y if y is not None else mp.mpf(0))
            if isinstance(v, mp.mpc):
                if abs(v.imag) > mp.mpf(10)**(-15): v = None
                else: v = v.real
        except Exception:
            v = None
        r = rnd(v)
        if r is not None: ok += 1
        vals.append(r)
    if ok < 3: return None
    return tuple(vals)

def add_class(t, e, s):
    sig = numeric_sig(e)
    if sig is None or sig in classes: return False
    classes[sig] = (s, t, e)
    by_size.setdefault(s, []).append(sig)
    return True

def target_sigs():
    out = {}
    names = UNARY if ARITY == "unary" else BINARY
    for n in names:
        vals = []
        for x, y in POINTS:
            vals.append(rnd(catalog_value(n, x, y)))
        out[n] = tuple(vals)
    return out

def match_targets(tsigs, found):
    for n, ts in tsigs.items():
        if n in found: continue
        for s in sorted(by_size):
            hit = None
            for sig in by_size[s]:
                good = 0; bad = False
                for a, b in zip(sig, ts):
                    if b is None: continue
                    if a is None or a != b:
                        bad = True; break
                    good += 1
                if not bad and good >= 3:
                    hit = classes[sig]; break
            if hit:
                found[n] = hit; break

def J_apply(e):
    r = sp.integrate(e.subs(X, T), (T, 0, X))
    return r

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
                        if kind == "mul" and sp.default_sort_key(classes[a][1]) > sp.default_sort_key(classes[b][1]):
                            continue
                        if kind == "sub": e = ea - eb
                        elif kind == "mul": e = ea * eb
                        else:
                            if eb == 0: continue
                            e = ea / eb
                        add_class((kind, classes[a][1], classes[b][1]), e, s)
        if LEVEL >= 1:
            for a in list(by_size.get(s-1, [])):
                signal.setitimer(signal.ITIMER_REAL, LIMIT)
                try:
                    e = J_apply(classes[a][2])
                except TO:
                    TIMEOUTS[0] += 1
                    continue
                except Exception:
                    continue
                finally:
                    signal.setitimer(signal.ITIMER_REAL, 0)
                add_class(("J", classes[a][1]), e, s)
            for s1 in range(1, s-1):
                s2 = s-1-s1
                for a in list(by_size.get(s1, [])):
                    for b in list(by_size.get(s2, [])):
                        e = classes[a][2].subs(X, classes[b][2])
                        add_class(("comp", classes[a][1], classes[b][1]), e, s)
        reached = s
        match_targets(tsigs, found)
        msg = "size %d: new classes %d, total %d, found %d, t=%ds" % (s, len(classes)-n0, len(classes), len(found), time.time()-t0)
        print(msg, flush=True); log.append(msg)
    res = {"level": LEVEL, "arity": ARITY, "reached_size": reached, "log": log,
           "found": {n: {"size": v[0], "expr": show(v[1])} for n, v in found.items()},
           "missing": [n for n in tsigs if n not in found], "timeouts": TIMEOUTS[0], "per_call_limit_s": LIMIT}
    json.dump(res, open("result_L%d_%s.json" % (LEVEL, ARITY), "w"), indent=1, ensure_ascii=False)
    print(json.dumps(res["found"], indent=1, ensure_ascii=False)); print("missing", res["missing"])

if __name__ == "__main__":
    run()
