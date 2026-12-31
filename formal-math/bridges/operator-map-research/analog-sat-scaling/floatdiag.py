"""Float64 replay of the same fixed-step Euler rule and initial state, long horizon,
to see whether unsolved runs eventually solve, cycle in sign pattern, or wander.
Numerical only; float signs are not certified."""
import sys, json
sys.dont_write_bytecode = True
from shared_instr import *

def replay(n, clauses, seed, h, max_steps):
    var, c = E.build(n, clauses)
    s = [float(v) for v in E.lcg_initial(n, seed)]
    a = [1.0] * len(var)
    hf = float(h)
    pats, uns_hist = [], []
    solved_at = None
    for k in range(max_steps + 1):
        pat = tuple(v >= 0 for v in s)
        u = sum(0 if any(pat[var[j][q]] == (c[j][q] > 0) for q in range(3)) else 1 for j in range(len(var)))
        pats.append(pat); uns_hist.append(u)
        if u == 0:
            solved_at = k; break
        ds, da = E.deriv(n, var, c, s, a)
        s = [max(-1.0, min(1.0, s[i] + hf * ds[i])) for i in range(n)]
        a = [a[j] + hf * da[j] for j in range(len(var))]
    tail = pats[-60:]
    pers = [p for p in range(1, 31) if len(tail) > 2 * p and all(tail[i] == tail[i + p] for i in range(len(tail) - p))]
    # eventual period: first index after which pattern sequence is periodic
    return dict(solved_at=solved_at, steps_run=len(pats) - 1, distinct=len(set(pats)),
                distinct_tail60=len(set(tail)), tail_periods=pers,
                unsat_tail=[min(uns_hist[-60:]), max(uns_hist[-60:])], min_unsat=min(uns_hist),
                max_abs_s=max(abs(v) for v in s), patterns_tail=["".join("+" if b else "-" for b in p) for p in tail[-12:]])

if __name__ == "__main__":
    hs = sys.argv[1]; horizon = int(sys.argv[2]); out = sys.argv[3]
    R = [json.loads(l) for l in open(sys.argv[4])]
    inst = json.load(open("instances_used.json"))
    res = []
    for r in R:
        if r["status"] == "solved": continue
        i = inst[str(r["n"])][r["k"]]
        d = replay(r["n"], i["clauses"], i["ic_seed"], F(hs), horizon)
        d.update(n=r["n"], k=r["k"], seed=r["seed"], h=hs, shared_status=r["status"], shared_steps=r["steps"])
        res.append(d)
        print({x: d[x] for x in d if x != "patterns_tail"}, flush=True)
    json.dump(res, open(out, "w"), indent=1)
