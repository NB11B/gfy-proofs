from shared import *
from multiprocessing import Pool
from collections import Counter

def work(args):
 n,k=args
 data=json.load(open(BASE+"instances.json"))
 inst=data[str(n)]["instances"][k]
 r=run(n,inst["clauses"],inst["ic_seed"],h=F(1),method="euler",max_steps=60,time_cap=20)
 return dict(n=n,seed=inst["seed"],**{x:r[x] for x in ["status","steps","precision","live_nodes"]})

def smaller(r):
 data=json.load(open(BASE+"instances.json"))
 n=r["n"]
 inst=next(i for i in data[str(n)]["instances"] if i["seed"]==r["seed"])
 out=[]
 for h in [F(1,4),F(1,8)]:
   z=run(n,inst["clauses"],inst["ic_seed"],h=h,method="euler",max_steps=160,time_cap=15)
   out.append(dict(n=n,seed=r["seed"],h=str(h),**{x:z[x] for x in ["status","steps","precision","live_nodes"]}))
 return out

if __name__=="__main__":
 rs=[json.loads(l) for l in open("results.jsonl")]
 keys=sorted(set((r["n"],r["seed"]) for r in rs))
 for label,cond in [("previous",lambda r:r["previous_status"]=="solved"),("shared",lambda r:r["status"]=="solved")]:
   solved=set((r["n"],r["seed"]) for r in rs if cond(r))
   print(label,"instances",len(solved),"of",len(keys))
 with Pool(6) as p:
   big=p.map(work,[(n,k) for n in [20,40,60] for k in range(5)])
   sm=p.map(smaller,json.load(open("diagnosis.json")))
 json.dump(dict(larger=big,smaller=[x for xs in sm for x in xs]),open("extensions.json","w"),indent=1)
 for n in [20,40,60]:
   q=[x for x in big if x["n"]==n]
   print(n,q)
 print("smaller")
 for xs in sm:
  print(xs)
