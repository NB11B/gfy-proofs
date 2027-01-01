import sys,json,pickle,time,copy,subprocess
from fractions import Fraction
from math import factorial,lcm,gcd
from integercheck import *

def export(e,fps):
 D,H,prep,scales,nz=build_h(e,fps)
 fac=factorial(N-1)
 den=1
 for rt in H:
  den=lcm(den,rt.denominator)
 qden=den**(N-1)
 groups=[]
 for rt,h in H.items():
  # Reduce common content of each group for smaller arithmetic.
  content=0
  for x in h:
   if x:
    content=gcd(content,x)
    if content==1:break
  if content>1:
   hh=[x//content for x in h]
  else:
   hh=h;content=1
  if rt==0:
   ex=[fac*qden*content]+[0]*(N-1)
  else:
   ex=[]
   p,q=rt.numerator,rt.denominator
   rd=den//q
   fn=1
   for n in range(N):
    if n:fn*=n
    ex.append((fac//fn)*(p**n)*(q**(N-1-n))*(rd**(N-1))*content)
  groups.append((hh,ex))
 held=N-(e["cols"]+4)
 meta=dict(word=e["word"],group=e["group"],N=N,held_out=held,
           scales=sorted(map(str,scales)),prep_ok=prep==e["prep"],
           nontrivial=bool(nz and len(scales)>=2 and e["cols"]==len(e["terms"])))
 return groups,meta

def run(items,name):
 path=f"/workspace/research/close-verification-remaining/{name}.hex"
 metas=[]
 with open(path,"w") as f:
  f.write(str(len(items))+"\n")
  for label,e,fps in items:
   groups,meta=export(e,fps)
   meta["check"]=label
   metas.append(meta)
   f.write(str(len(groups))+"\n")
   for h,ex in groups:
    for arr in (h,ex):
     f.write("\n".join(format(x,"x") for x in arr)+"\n")
 results=[]
 with open(path) as f:
  p=subprocess.Popen(["/workspace/research/close-verification-remaining/gmpconv"],stdin=f,stdout=subprocess.PIPE,text=True)
  for line in p.stdout:
   cs,bad,width=map(int,line.split())
   m=metas[cs]
   m["first_nonzero"]=None if bad<0 else bad
   m["ok"]=bad<0 and m["held_out"]>=20 and m["prep_ok"] and m["nontrivial"]
   results.append(m)
   print(json.dumps(m,ensure_ascii=False),flush=True)
  if p.wait()!=0:raise RuntimeError("GMP checker failed")
 assert len(results)==len(items)
 with open(f"/workspace/research/close-verification-remaining/{name}_results.jsonl","w") as f:
  for m in results:f.write(json.dumps(m,ensure_ascii=False)+"\n")

if __name__=="__main__":
 from series_test import build,pending
 cache=pickle.load(open("/workspace/research/close-verification-remaining/series.pkl","rb"))
 mode=sys.argv[1]
 if mode=="pending":
  items=[("saved",e,cache[e["word"]]) for e in pending()]
 else:
  v.init()
  eqs=[json.loads(l) for l in open(v.BASE+"/dd_close_equations.jsonl") if l.strip()]
  items=[]
  for e in eqs:
   if e["word"]=="Fix(takagi_egf; Jq_1/2)":
    fps=build(e["word"])
    items.append(("saved",e,fps))
    a=copy.deepcopy(e)
    for t in a["terms"]:
     if Fraction(t["coeff"]):
      t["coeff"]=str(Fraction(t["coeff"])+1);break
    items.append(("altered_control",a,fps))
   elif e["word"]=="Fix(takagi_ogf; J∘S_2)":
    items.append(("trivial_control",e,build(e["word"])))
 run(items,mode)
