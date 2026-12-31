from shared import *
from multiprocessing import Pool
from collections import Counter

def diag(r):
    import shared
    data=json.load(open(BASE+"instances.json"))
    n=r["n"]
    inst=next(i for i in data[str(n)]["instances"] if i["seed"]==r["seed"])
    # Record certified sign patterns at each step through the existing compactor.
    var,c=E.build(n,inst["clauses"])
    patterns=[]
    original=DAG.compact
    def wrapped(self, roots):
        p=max(self.cache)
        iv=self.evaluate(p)
        signs=[]
        for j in roots[:n]:
            lo,hi=iv[j]
            signs.append(True if lo>=0 else False if hi<0 else None)
        patterns.append(signs)
        return original(self,roots)
    DAG.compact=wrapped
    try:
        rr=run(n,inst["clauses"],inst["ic_seed"],h=F(r["h"]),method=r["method"],max_steps=60,time_cap=30)
    finally:
        DAG.compact=original
    counts=[]
    canonical=[]
    for signs in patterns:
        unknown=sum(x is None for x in signs)
        definite=possible=0
        for j,cl in enumerate(inst["clauses"]):
            vals=[(None if signs[abs(l)-1] is None else signs[abs(l)-1]==(l>0)) for l in cl]
            if not any(v is True for v in vals):
                if all(v is False for v in vals): definite+=1
                else: possible+=1
        counts.append([definite,definite+possible])
        canonical.append(tuple(signs))
    tail=canonical[-20:]
    periods=[p for p in range(1,11) if len(tail)>p and all(tail[i]==tail[i+p] for i in range(len(tail)-p))]
    return dict(n=n,seed=r["seed"],method=r["method"],h=r["h"],status=rr["status"],
                periods=periods,tail_unsat=counts[-20:],distinct_tail=len(set(tail)),
                unknown_tail=sum(x is None for s in tail for x in s))

if __name__=="__main__":
    rs=[json.loads(l) for l in open("results.jsonl")]
    bad=[r for r in rs if r["status"]!="solved"]
    with Pool(6) as p: out=p.map(diag,bad)
    json.dump(out,open("diagnosis.json","w"),indent=1)
    for o in out: print(o)
