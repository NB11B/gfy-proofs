from shared import *
from multiprocessing import Pool
from collections import Counter

def work(prev):
    data=json.load(open(BASE+"instances.json"))
    n=prev["n"]
    inst=next(i for i in data[str(n)]["instances"] if i["seed"]==prev["seed"])
    limit=min(prev["steps"], 4 if prev["method"]=="euler" else 2)
    if prev["status"]=="solved":
        limit=prev["steps"]
    r=run(n,inst["clauses"],inst["ic_seed"],h=F(prev["h"]),method=prev["method"],
          max_steps=limit,time_cap=120,verify=True)
    return dict(n=n,seed=prev["seed"],method=prev["method"],h=prev["h"],
                status=r["status"],steps=r["steps"],bound_checks=r["bound_checks"],
                states=r["exact_checked_states"])

if __name__=="__main__":
    prev=[json.loads(l) for l in open(BASE+"exact_results.jsonl")]
    with Pool(6) as pool:
        out=pool.map(work,prev)
    json.dump(out,open("verification.json","w"),indent=1)
    print("runs",len(out),"states",sum(r["states"] for r in out),
          "checks",sum(r["bound_checks"] for r in out),Counter(r["status"] for r in out))
