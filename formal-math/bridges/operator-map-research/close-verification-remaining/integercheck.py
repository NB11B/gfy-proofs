import sys,json,pickle,time,copy
sys.dont_write_bytecode=True
sys.path.insert(0,"/workspace/research/emergence-engine")
from collections import defaultdict
from fractions import Fraction
from math import factorial,lcm,gcd
import verify_close as v

N=260

def common(values):
 d=1
 seen=set()
 for x in values:
  if x:
   z=x.denominator
   if z not in seen:
    seen.add(z)
    if d % z:
     d=lcm(d,z)
 return d

def scaled(x,d):
 if not x:return 0
 assert d % x.denominator == 0
 return x.numerator*(d//x.denominator)

def build_h(eq,fps):
 c=list(fps.coeffs);prep=[]
 if fps.beta:
  ratio=Fraction(1);cc=[]
  for n,val in enumerate(c):
   if n:ratio*= (fps.beta+n)/n
   cc.append(val*ratio)
  c=cc;prep.append(f"Gamma_unweight({fps.beta})")
 if "ogf" in eq["seed"]:
  c=[c[n]/factorial(n) for n in range(len(c))]
  prep.append("Borel")

 # Determine common denominators without building all fractional intermediate values.
 groups=defaultdict(list)
 scales=set();nz=0
 for t in eq["terms"]:
  co=Fraction(t["coeff"])
  if not co:continue
  nz+=1
  rt=Fraction(t["exp_rate"])
  if t["side"]=="lhs":
   scales.add(Fraction(t["scale"]))
   groups[(rt,t["deriv"],Fraction(t["scale"]))].append((t["x_power"],co))
  elif t["side"]=="rhs":
   groups[(rt,None,None)].append((t["x_power"],co))
  else:raise ValueError(t)

 dc=common(c)
 ci=[scaled(x,dc) for x in c]
 ds=[ci]
 cur=ci[:N+eq["r"]]
 ds=[cur[:N]]
 for _ in range(eq["r"]):
  cur=[cur[n+1]*(n+1) for n in range(len(cur)-1)]
  ds.append(cur[:N])

 D=dc
 coef_d=common([co for arr in groups.values() for _,co in arr])
 D=D*coef_d
 scale_d=1
 for _,i,sc in groups:
  if sc is not None:
   scale_d=lcm(scale_d,sc.denominator)
 D*=scale_d**(N-1)

 H=defaultdict(lambda:[0]*N)
 dilcache={}
 for (rt,i,sc),arr in groups.items():
  h=H[rt]
  if i is None:
   for k,co in arr:
    if k<N:h[k]+=scaled(co,D)
   continue
  key=(i,sc)
  if key not in dilcache:
   sd=scale_d
   # sd**(N-1) * sc**n is integer
   base=[0]*N
   factor=D//dc
   # Do not multiply by factor here; combine coefficients separately.
   # Compute dil[n] = ds[i][n] * sc**n * sd**(N-1)
   p,q=sc.numerator,sc.denominator
   dd=sc.denominator
   # Use recurrence backwards to construct powers efficiently.
   ratio=sd//dd
   for n in range(N):
    if ds[i][n]:
     base[n]=ds[i][n]*(p**n)*(dd**(N-1-n))*(ratio**(N-1))
   dilcache[key]=base
  base=dilcache[key]
  for k,co in arr:
   mult=co*(D//(dc*scale_d**(N-1)))
   assert mult.denominator==1
   m=mult.numerator
   for n in range(k,N):
    if base[n-k]:
     h[n]+=m*base[n-k]
 return D,{rt:h for rt,h in H.items() if any(h)},prep,scales,nz

if __name__=="__main__":
 cache=pickle.load(open("series.pkl","rb"))
 from series_test import pending
 for e in pending():
  t=time.monotonic()
  D,H,prep,sc,nz=build_h(e,cache[e["word"]])
  print(e["word"],"time",round(time.monotonic()-t,3),"D",D.bit_length(),"rates",len(H),"H bits",max(abs(x).bit_length() for h in H.values() for x in h),flush=True)
