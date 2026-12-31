"""Build small families of explicit constructions, verify them, and retain the shortest."""
import sys,json,time,signal
import sympy as sp
from evaluate import ev,X,Y
from engine import size,show

class TO(BaseException):pass
def handler(*a):raise TO()
signal.signal(signal.SIGALRM,handler)

O=("1",);x=("x",);y=("y",)
sub=lambda a,b:("sub",a,b)
mul=lambda a,b:("mul",a,b)
div=lambda a,b:("div",a,b)
J=lambda a:("J",a)
comp=lambda a,b:("comp",a,b)
zero=sub(O,O)
neg=lambda a:sub(zero,a)
add=lambda a,b:sub(a,neg(b))
add2=lambda a,b:sub(O,sub(sub(O,a),b))
Fix=lambda g,o:("Fix",g,o)
app=lambda o,g:("app",o,g)
two=sub(O,neg(O))
halfc=comp(J(x),O)
x2=mul(x,x)
y2=mul(y,y)

def addmin(*args):
 a,b=args
 return [add(a,b),add2(a,b)]

def sums(a,b): return [add(a,b),add2(a,b),sub(b,neg(a))]

targets={
"add":X+Y,"arccos":sp.acos(X),"arcosh":sp.acosh(X),"arcsin":sp.asin(X),"arctan":sp.atan(X),
"arsinh":sp.asinh(X),"artanh":sp.atanh(X),"avg":(X+Y)/2,"cos":sp.cos(X),"cosh":sp.cosh(X),
"div":X/Y,"exp":sp.exp(X),"half":X/2,"hypot":sp.sqrt(X**2+Y**2),"inv":1/X,"ln":sp.log(X),
"logx":sp.log(Y)/sp.log(X),"minus":-X,"mul":X*Y,"pow":X**Y,"sigma":1/(1+sp.exp(-X)),
"sin":sp.sin(X),"sinh":sp.sinh(X),"sqr":X**2,"sqrt":sp.sqrt(X),"sub":X-Y,
"tan":sp.tan(X),"tanh":sp.tanh(X)}

def parse(v):
 if isinstance(v,tuple):return v
 if "tree" in v:return eval(v["tree"])
 return parse_infix(v["expr"])
from structured import parse_infix

import mpmath as mp
from catalog import *
mp.mp.dps=40
PTS=[(Fraction(1,3),Fraction(2,3)),(Fraction(1,2),Fraction(1,3)),
     (Fraction(2,3),Fraction(3,4)),(Fraction(3,2),Fraction(5,4)),
     (Fraction(5,2),Fraction(2,5)),(Fraction(7,5),Fraction(3,2))]
from fractions import Fraction

VC={}
def verify(n,t):
 key=(n,t)
 if key in VC:return VC[key]
 sym=False
 try:
  signal.setitimer(signal.ITIMER_REAL,2)
  e=ev(t)
  d=sp.simplify(e-targets[n])
  sym=(d==0)
  if not sym:
   d2=sp.simplify(sp.diff(e-targets[n],X)) if n not in ("arccos","arcosh","ln") else None
   # derivative check needs an anchor point
   if d2==0:
    anchor=(e-targets[n]).subs({X:sp.Rational(1,3),Y:sp.Rational(2,3)})
    if sp.simplify(anchor)==0:sym=True
 except BaseException as ex:
  if isinstance(ex,KeyboardInterrupt):raise
 finally:signal.setitimer(signal.ITIMER_REAL,0)
 try:
  signal.setitimer(signal.ITIMER_REAL,3)
  e=ev(t)
  f=sp.lambdify((X,Y),e,modules=["mpmath", {"Integral": None}])
  checked=0;bad=False
  for a,b in PTS:
   av,bv=mpf(a),mpf(b)
   tv=catalog_value(n,av,bv)
   if tv is None:continue
   if isinstance(tv,mp.mpc):
    if abs(tv.imag)>mp.mpf(10)**-30:continue
    tv=tv.real
   try:
    v=f(av,bv)
    if abs(v-tv)>mp.mpf(10)**-25*(1+abs(tv)):
     bad=True;break
    checked+=1
   except Exception:
    bad=True;break
  ok=(not bad and checked>=3)
 except BaseException as ex:
  if isinstance(ex,KeyboardInterrupt):raise
  ok=False;checked=0
 finally:signal.setitimer(signal.ITIMER_REAL,0)
 VC[key]={"ok":ok,"symbolic":bool(sym),"points":checked}
 return VC[key]

def load(path):
 try:return json.load(open(path))["found"]
 except FileNotFoundError:return {}

def run():
 final={}
 prev={}
 for level in range(4):
  best={}
  def offer(n,t,src):
   s=size(t)
   if n in best and best[n]["size"]<=s:return
   v=verify(n,t)
   if v["ok"]:
    best[n]={"size":s,"expr":show(t),"tree":repr(t),"source":src,**v}
   else:
    print("REJECT",level,n,show(t),flush=True)

  for a in ("unary","binary"):
   for n,v in load("result_L%d_%s.json"%(level,a)).items():
    if level==0 or (level==1 and (a=="unary" and v["size"]<=10 or a=="binary" and v["size"]<=9)):
     offer(n,parse(v),"L%d enumeration"%level)
  for n,v in prev.items():
   offer(n,parse(v),v["source"])
  if level>=2:
   for n,v in load("result_L%d.json"%level).items():
    offer(n,parse(v),"structured L%d"%level)

  def get(n):return parse(best[n]) if n in best else None
  def trial(n,cands,src="supplementary construction"):
   if n is None:return
   for t in sorted(set(cands),key=size):
    offer(n,t,src if src else "")
    if n in best and best[n]["size"]==size(t):return

  if level>=1:
   for _ in range(2):
    src="supplementary construction (L%d)"%level
    art=J(div(O,sub(O,x2)))
    trial("artanh",[art],src)
    trial("arctan",[J(div(O,a)) for a in sums(O,x2)],src)
    logs=[]
    for a in sums(O,x):
     logs.append(comp(J(div(O,a)),sub(x,O)))
    A=get("artanh")
    if A:
     for a in sums(x,O):
      logs += [mul(two,comp(A,div(sub(x,O),a))), mul(comp(A,div(sub(x,O),a)),two)]
    trial("ln",logs,src)

    if level>=3:
     rs=[]
     for seed,op in [(O,("Ja",1,2)),(x,("Ja",1,2))]:
      a=app(op,seed)
      rs.append(div(a,comp(a,O)))
     # J^(3/2) 1 = x^(3/2)/Gamma(5/2); divide by x to get sqrt
     a=app(("Ja",3,2),O)
     rs.append(div(div(a,comp(a,O)),x))
     trial("sqrt",rs,src)

    trial("avg",[sub(x,mul(halfc,sub(x,y)))],src)
    E,L,R=get("exp"),get("ln"),get("sqrt")
    S,C,SH,CH=get("sin"),get("cos"),get("sinh"),get("cosh")
    if S and C:trial("tan",[div(S,C)],src)
    if SH and CH:trial("tanh",[div(SH,CH)],src)
    sig=[]
    if E:
     for ee in [comp(E,neg(x)),div(O,E)]:
      for a in sums(O,ee):sig.append(div(O,a))
    TH=get("tanh")
    if TH:
     for a in sums(O,TH):
      sig += [mul(halfc,a),div(a,two)]
    trial("sigma",sig,src)
    if L:
     trial("logx",[div(comp(L,y),L)],src)
     if E:trial("pow",[comp(E,mul(L,y)),comp(E,mul(y,L))],src)
    if R:
     trial("hypot",[comp(R,a) for a in sums(x2,y2)],src)
     trial("arcsin",[J(div(O,comp(R,sub(O,x2))))],src)
     trial("arsinh",[J(div(O,comp(R,a))) for a in sums(O,x2)],src)
     if L:
      cs=[]
      for a in sums(x,comp(R,sub(x2,O))):cs.append(comp(L,a))
      trial("arcosh",cs,src)
    AS=get("arcsin")
    if AS:trial("arccos",[sub(comp(AS,O),AS)],src)
  final[str(level)]=best
  prev=best
  print("L%d: %d/28"%(level,len(best)),flush=True)
 json.dump(final,open("final_results.json","w"),indent=1,ensure_ascii=False)

if __name__=="__main__":run()
