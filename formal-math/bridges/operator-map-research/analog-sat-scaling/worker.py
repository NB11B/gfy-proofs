"""One shared-exact run. Usage: worker.py n k h max_steps time_cap out.jsonl
Exploratory, numerical. Appends one JSON line."""
import sys, json, time, os
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shared_instr import *

def cycle_info(pats):
    # Look at the tail: does the certified sign pattern repeat with a short period?
    tail = pats[-40:]
    best = None
    for per in range(1, 9):
        if len(tail) >= 4 * per and all(tail[i] == tail[i + per] for i in range(len(tail) - per)):
            best = per
            break
    distinct = len(set(pats))
    return best, distinct

def float_euler(n, clauses, seed, h, max_steps):
    # Same fixed-step Euler rule and same rational initial state, in float64.
    var, c = E.build(n, clauses)
    s = [float(v) for v in E.lcg_initial(n, seed)]
    a = [1.0] * len(var)
    hf = float(h)
    def uns(s):
        return sum(0 if any((s[var[j][q]] >= 0) == (c[j][q] > 0) for q in range(3)) else 1 for j in range(len(var)))
    if uns(s) == 0:
        return 0, "solved"
    for k in range(1, max_steps + 1):
        ds, da = E.deriv(n, var, c, s, a)
        s = [max(-1.0, min(1.0, s[i] + hf * ds[i])) for i in range(n)]
        a = [a[j] + hf * da[j] for j in range(len(var))]
        if uns(s) == 0:
            return k, "solved"
    return max_steps, "max_steps"

def main():
    n, k, hs, ms, tc, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), float(sys.argv[5]), sys.argv[6]
    h = F(hs)
    inst = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "instances_used.json")))[str(n)][k]
    t0 = time.time()
    r = run(n, inst["clauses"], inst["ic_seed"], h=h, method="euler", max_steps=ms, time_cap=tc)
    wall = time.time() - t0
    tr = r.pop("trace")
    pats = [t["pattern"] for t in tr]
    per, distinct = cycle_info(pats)
    fs, fst = float_euler(n, inst["clauses"], inst["ic_seed"], h, ms)
    rec = dict(n=n, k=k, seed=inst["seed"], ic_seed=inst["ic_seed"], h=hs, m=len(inst["clauses"]),
               status=r["status"], steps=r["steps"], analog_time=str(h * r["steps"]),
               final_precision=r["precision"], peak_precision=max(t["precision"] for t in tr),
               precision_path=sorted(set(t["precision"] for t in tr)),
               live_nodes=r["live_nodes"], peak_live_nodes=max(t["live_nodes"] for t in tr),
               created_nodes=r["created_nodes"], wall_s=round(wall, 2),
               max_unknown_signs=max(t["unknown_signs"] for t in tr),
               tail_cycle_period=per if r["status"] != "solved" else None,
               distinct_patterns=distinct, states_recorded=len(tr),
               float_steps=fs, float_status=fst,
               dpll_decisions=inst["dpll_decisions"],
               trace=[(t["step"], t["live_nodes"], t["precision"], t["unknown_signs"], t["t"]) for t in tr],
               patterns=pats)
    with open(out, "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(n, k, hs, rec["status"], rec["steps"], "prec", rec["peak_precision"], "nodes", rec["live_nodes"], "wall", rec["wall_s"], "float", fs, "cycle", rec["tail_cycle_period"], flush=True)

if __name__ == "__main__":
    main()
