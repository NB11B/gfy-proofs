import json, sys, time
from multiprocessing import Pool
from ctds_float import run_ctds

data = json.load(open("instances.json"))
ns = [int(x) for x in sys.argv[1].split(",")]
out = sys.argv[2]
TMAX = float(sys.argv[3]) if len(sys.argv) > 3 else 5000.0
MAXST = int(sys.argv[4]) if len(sys.argv) > 4 else 3_000_000

def job(args):
    n, inst = args
    cl = [tuple(c) for c in inst["clauses"]]
    t0 = time.time()
    r = run_ctds(n, cl, seed=inst["ic_seed"], tmax=TMAX, max_steps=MAXST)
    r.update(n=n, seed=inst["seed"], wall=time.time() - t0, dpll=inst["dpll"])
    return r

jobs = [(n, inst) for n in ns for inst in data[str(n)]["instances"]]
with Pool(6) as p, open(out, "w") as f:
    for r in p.imap_unordered(job, jobs):
        f.write(json.dumps(r) + "\n"); f.flush()
        print(r["n"], r["seed"], r["status"], "t=%.3f" % r["t_end"], "steps", r["steps"], "log2a=%.2f" % r["log2_max_a"], "wall %.1f" % r["wall"], flush=True)
