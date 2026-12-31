"""Supplementary bounded symbolic enumeration of structured constructions.
Adds only verified witnesses; does not claim exhaustive search."""
import sys, json, time, signal
import sympy as sp
import mpmath as mp
from evaluate import ev,X,Y
from engine import size,show
from catalog import *

LEVEL=int(sys.argv[1]) if len(sys.argv)>1 else 3
O=("1",);x=("x",);y=("y",)
sub=lambda a,b:("sub",a,b)
mul=lambda a,b:("mul",a,b)
div=lambda a,b:("div",a,b)
J=lambda a:("J",a)
comp=lambda a,b:("comp",a,b)
neg=lambda a:sub(sub(O,O),a)
add=lambda a,b:sub(a,neg(b))
Fix=lambda g,o:("Fix",g,o)
app=lambda o,g:("app",o,g)

class TO(Exception): pass
def h(*a): raise TO()
signal.signal(signal.SIGALRM,h)

mp.mp.dps=25
UP=[Fraction(1,3),Fraction(2,3),Fraction(3,2),Fraction(5,2),Fraction(7,5)]
# Seeded numeric screening only; verify.py performs final checks.
POINTS=[(u,v) for u,v in [(Fraction(1,3),Fraction(2,3)),(Fraction(2,3),Fraction(1,3)),
 (Fraction(3,2),Fraction(5,2)),(Fraction(5,2),Fraction(3,2)),(Fraction(7,5),Fraction(2,5)),
 (Fraction(1,2),Fraction(3,4))]]

def val(v):
 try:
  if isinstance(v,mp.mpc):
   if abs(v.imag)>mp.mpf(10)**-18:return None
   v=v.real
  if not mp.isfinite(v):return None
  return mp.mpf(v)
 except Exception:return None

SIG={}
def signature(t):
 if t in SIG:return SIG[t]
 out=None
 try:
  signal.setitimer(signal.ITIMER_REAL,3)
  e=ev(t)
  f=sp.lambdify((X,Y),e,modules="mpmath")
  row=[]
  for u,v in POINTS:
   try: row.append(val(f(mpf(u),mpf(v))))
   except Exception: row.append(None)
  out=row
 except Exception:out=None
 finally:signal.setitimer(signal.ITIMER_REAL,0)
 SIG[t]=out
 return out

from fractions import Fraction
TG={}
for n in ALL_OPS:
 TG[n]=[val(catalog_value(n,mpf(u),mpf(v))) if (n in BINARY or True) else None for u,v in POINTS]

def match(sig,n):
 if sig is None:return False
 ok=0
 for a,b in zip(sig,TG[n]):
  if b is None:
   continue
  if a is None or abs(a-b)>mp.mpf(10)**-15*(1+abs(b)):return False
  ok+=1
 return ok>=3

def load(l,a):
 try:return json.load(open("result_L%d_%s.json"%(l,a)))["found"]
 except FileNotFoundError:return {}

from structured import parse_infix
def tree(v):
 return eval(v["tree"]) if "tree" in v else parse_infix(v["expr"])

def run():
 t0=time.time()
 best={}
 def offer(n,t,src):
  if n not in best or size(t)<best[n]["size"]:
   best[n]={"size":size(t),"expr":show(t),"tree":repr(t),"source":src}

 for l in range(min(LEVEL,1)+1):
  for a in ("unary","binary"):
   for n,v in load(l,a).items():
    if l==1 and a=="binary" and v["size"]>9:continue
    offer(n,tree(v),"L%d enumeration"%l)
 for l in range(2,LEVEL+1):
  try:d=json.load(open("result_L%d.json"%l))["found"]
  except FileNotFoundError:continue
  for n,v in d.items():offer(n,tree(v),v["source"])

 def check(t,src):
  sig=signature(t)
  if sig is None:return
  for n in ALL_OPS:
   if n in best and size(t)>=best[n]["size"]:continue
   if match(sig,n):offer(n,t,src)

 x2=mul(x,x)
 # rational integrands: small arithmetic combinations
 denom=[sub(O,x),sub(O,neg(x)),sub(x,O),sub(O,x2),sub(O,neg(x2)),
        sub(O,sub(O,neg(x))),div(O,x)]
 cands=[]
 for d in denom:
  ig=J(div(O,d))
  cands += [ig]
  for q in [x,sub(x,O),neg(x),div(sub(x,O),sub(x,neg(O))),div(x,y),y]:
   cands.append(comp(ig,q))
 for c in cands:check(c,"supplementary L1 construction" if LEVEL==1 else "supplementary construction")

 def get(n):return tree(best[n]) if n in best else None

 if LEVEL>=3:
  # normalize fractional integrals by evaluating the same function at 1
  roots=[]
  for p in range(1,4):
   for q in range(2,4):
    for seed in [O,x]:
     a=app(("Ja",p,q),seed)
     roots.append(div(a,comp(a,O)))
  # fractional integrals of reciprocal: normalize using products? handled by enumeration above
  for r in roots:check(r,"structured fractional normalization")

 # enumerate combinations of current witnesses with rational templates
 for iteration in range(3):
  before={n:v["size"] for n,v in best.items()}
  E=get("exp");L=get("ln");R=get("sqrt");H=get("half")
  cs=[]
  base_names=[n for n in ["exp","ln","sqrt","sin","cos","sinh","cosh","tanh","tan","arctan","artanh","arcsin","arsinh"] if n in best]
  args=[x,y,neg(x),sub(O,x),sub(x,O),sub(O,x2),sub(O,neg(x2)),sub(x2,O),
        sub(x2,neg(mul(y,y))),div(sub(x,O),add(x,O))]
  for n in base_names:
   a=get(n)
   for b in args:
    cs.append(comp(a,b))
    cs.append(J(div(O,comp(a,b))))
   cs += [div(O,a),div(O,add(O,a))]
  # quotients and compositions among recognized functions
  for n in base_names:
   for m in base_names:
    if n!=m:
     a,b=get(n),get(m)
     cs += [div(a,b),comp(a,b),J(div(O,comp(a,sub(O,x2)))),
            comp(a,add(x,comp(b,sub(x2,O)))),
            comp(a,add(x,comp(b,add(x2,O))))]
  for n in ["arcsin","arctan","artanh","arsinh"]:
   if n in best:
    a=get(n)
    cs.append(sub(comp(a,O),a))
  # ratio of logs, exponentials of products
  if L is not None:
   cs.append(div(comp(L,y),L))
   if E is not None:cs.append(comp(E,mul(L,y)))
  if R is not None and L is not None:
   # derivatives involving log are not needed
   pass
  # half constants
  hc=[comp(J(x),O),div(O,sub(O,neg(O)))]
  for n in base_names:
   a=get(n)
   for hh in hc:
    cs += [mul(hh,add(O,a)),div(add(O,a),sub(O,a))]

  cs=sorted(set(cs),key=lambda t:(size(t),repr(t)))
  for c in cs:
   if time.time()-t0>180:break
   check(c,"supplementary combination L%d"%LEVEL)
  after={n:v["size"] for n,v in best.items()}
  print("round",iteration+1,"candidates",len(cs),"found",len(best),"elapsed",int(time.time()-t0),flush=True)
  if before==after or time.time()-t0>180:break

 out={"level":LEVEL,"found":best,"missing":[n for n in ALL_OPS if n not in best]}
 json.dump(out,open("combined_L%d.json"%LEVEL,"w"),indent=1,ensure_ascii=False)
 for n in ALL_OPS:
  print(n, (str(best[n]["size"])+" "+best[n]["expr"]) if n in best else "missing",flush=True)

if __name__=="__main__":run()
