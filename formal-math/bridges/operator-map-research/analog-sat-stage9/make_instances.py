"""Build the fixed instance set: for each n, seeds 1000*n + s (s = 0,1,2,...) in order,
keep the first K satisfiable instances (checked by the DPLL baseline)."""
import json, sys
from satcommon import gen_instance, dpll_stats

def build_set(ns, K):
    out = {}
    for n in ns:
        kept = []; s = 0; tried = 0
        while len(kept) < K:
            seed = 1000 * n + s
            cl = gen_instance(n, seed)
            st = dpll_stats(n, cl)
            tried += 1
            if st["sat"]:
                kept.append(dict(seed=seed, ic_seed=s + 1, clauses=[list(c) for c in cl],
                                 dpll=dict(decisions=st["decisions"], conflicts=st["conflicts"],
                                           units=st["units"], nodes=st["nodes"])))
            s += 1
        out[n] = dict(instances=kept, tried=tried, m=len(kept[0]["clauses"]))
        print(n, "kept", len(kept), "tried", tried, "m", len(kept[0]["clauses"]), flush=True)
    return out

if __name__ == "__main__":
    ns = list(range(6, 62, 2))
    K = 20
    res = build_set(ns, K)
    json.dump(res, open("instances.json", "w"))
