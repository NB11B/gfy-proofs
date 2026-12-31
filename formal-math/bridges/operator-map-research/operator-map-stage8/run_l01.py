"""Driver for L0/L1 bounded enumeration using the worker of search_bounded."""
import sys, time, json
import sympy as sp
from catalog import *
from engine import size, show
import search_bounded as B
from search_bounded import X, Y, W, classes, by_size, add_class, match_targets, target_sigs

LEVEL = B.LEVEL; ARITY = B.ARITY; MAXS = B.MAXS; TIME_BUDGET = B.TIME_BUDGET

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
                        if kind == "mul" and repr(ta) > repr(tb):
                            continue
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
                e, sig = res
                add_class(("J", classes[a][1]), e, s, sig)
            for s1 in range(1, s-1):
                s2 = s-1-s1
                for a in list(by_size.get(s1, [])):
                    for b in list(by_size.get(s2, [])):
                        e = classes[a][2].subs(X, classes[b][2])
                        add_class(("comp", classes[a][1], classes[b][1]), e, s)
        reached = s
        match_targets(tsigs, found)
        msg = "size %d: new classes %d, total %d, found %d, timeouts %d, t=%ds" % (s, len(classes)-n0, len(classes), len(found), W.timeouts, time.time()-t0)
        print(msg, flush=True); log.append(msg)
    res = {"level": LEVEL, "arity": ARITY, "reached_size": reached, "log": log,
           "found": {n: {"size": v[0], "expr": show(v[1]), "tree": repr(v[1])} for n, v in found.items()},
           "missing": [n for n in tsigs if n not in found], "timeouts": W.timeouts, "calls": W.calls,
           "per_call_limit_s": B.CALL_LIMIT}
    json.dump(res, open("result_L%d_%s.json" % (LEVEL, ARITY), "w"), indent=1, ensure_ascii=False)
    print(json.dumps(res["found"], indent=1, ensure_ascii=False)); print("missing", res["missing"])

if __name__ == "__main__":
    run()
