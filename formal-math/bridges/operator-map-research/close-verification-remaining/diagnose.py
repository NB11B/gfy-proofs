import pickle,json,time,sys
from fractions import Fraction
from math import lcm,factorial
import fastcheck as f

cache=pickle.load(open("series.pkl","rb"))
eqs=[json.loads(l) for l in open(f.v.BASE+"/dd_close_equations.jsonl") if l.strip()]
for idx in [20,18,21]:
 e=eqs[idx]; fps=cache[e["word"]]; c=list(fps.coeffs); N=260
 t=time.monotonic()
 if "ogf" in e["seed"]:
  c=[c[n]/factorial(n) for n in range(len(c))]
 D=1
 for x in c: D=lcm(D,x.denominator)
 print(e["word"],"preprocess",round(time.monotonic()-t,3),"D",D.bit_length(),flush=True)
 ratios=[]
 for n in range(1,len(c)):
  if c[n-1].denominator:
   pass
 # check divisibility pattern
 div=sum(1 for n in range(1,len(c)) if c[n].denominator % c[n-1].denominator==0)
 print("successive denominator divisions",div,len(c)-1,flush=True)
