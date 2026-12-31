"""Description sizes of Stage 6/6b discrete iterations.
Tree counts, expanded into {div, mul, sub}, 1 and variables. No sharing."""
import json
import mpmath as mp
from catalog import *

def V(s):return (s,)
x,y,A,t,k,a=map(V,["x","y","A","t","k","a"])
one=V("1")
def sub(u,v):return ("sub",u,v)
def mul(u,v):return ("mul",u,v)
def div(u,v):return ("div",u,v)
zero=sub(one,one)
def neg(u):return sub(zero,u)
def add(u,v):return sub(u,neg(v))
two=sub(one,neg(one))
def half(u):return div(u,two)
def avg(u,v):return sub(u,half(sub(u,v)))

def size(e):
 return 1+sum(size(c) for c in e[1:]) if isinstance(e,tuple) else 0

def subst(e,mpng):
 if len(e)==1 and e[0] in mpng:return mpng[e[0]]
 if len(e)==1:return e
 h=e[0]
 if h=="iter":
  return ("iter",tuple(subst(q,mpng) for q in e[1]),tuple(subst(q,mpng) for q in e[2]),subst(e[3],mpng))
 return (h,)+tuple(subst(c,mpng) for c in e[1:])

def psize(e):
 if e[0]=="iter":
  # one limit node plus initial values, simultaneous updates, and readout
  return 1+sum(map(psize,e[1]))+sum(map(psize,e[2]))+psize(e[3])
 return 1+sum(psize(c) for c in e[1:])

def show(e):
 h=e[0]
 if len(e)==1:return h
 if h=="iter":
  names=["A","t","k"] if len(e[1])==3 else ["a"]
  return "lim["+", ".join(n+"₀="+show(v) for n,v in zip(names,e[1]))+"; "+", ".join(n+"′="+show(v) for n,v in zip(names,e[2]))+"; out="+show(e[3])+"]"
 return "("+show(e[1])+{"sub":"−","mul":"·","div":"/"}[h]+show(e[2])+")"

def series(t0,ratio):
 return ("iter",(zero,t0,one),(add(A,t),mul(t,ratio),add(k,one)),A)

x2=mul(x,x)
P={}
P["div"]=div(x,y);P["mul"]=mul(x,y);P["sub"]=sub(x,y)
P["inv"]=div(one,x);P["sqr"]=x2;P["minus"]=neg(x);P["half"]=half(x)
P["add"]=add(x,y);P["avg"]=avg(x,y)

def ev(e,env):
 h=e[0]
 if len(e)==1:
  return mp.mpf(1) if h=="1" else env[h]
 if h=="iter":
  init=[ev(q,env) for q in e[1]]
  names=["A","t","k"] if len(init)==3 else ["a"]
  en=dict(env)
  en.update(zip(names,init))
  for _ in range(180):
   nxt=[ev(q,en) for q in e[2]]
   en.update(zip(names,nxt))
  return ev(e[3],en)
 u,v=ev(e[1],env),ev(e[2],env)
 return {"sub":lambda:u-v,"mul":lambda:u*v,"div":lambda:u/v}[h]()

def call(n,**kw):
 mapping={a:b for a,b in kw.items()}
 # nested composed programs use same state names; numerical evaluator uses local env,
 # but substituting a program into another program needs distinct binding.
 # Use explicit symbolic substitution wrapper to preserve scopes in numerical checks.
 return ("call",n,tuple(mapping.get("u",x)),) 

def C(n,u,v=None):
 return ("call",n,u) if v is None else ("call",n,u,v)

P["exp"]=series(one,div(x,k))
sin_den=add(k,add(k,mul(add(k,k),add(k,k))))
P["sin"]=series(x,div(x2,neg(sin_den)))
P["sinh"]=series(x,div(x2,sin_den))
P["cos"]=series(one,div(x2,add(k,sub(k,mul(add(k,k),add(k,k))))))
P["cosh"]=series(one,div(x2,mul(k,mul(two,add(k,sub(k,one))))))
P["arctan"]=series(div(x,add(one,x2)),mul(div(add(k,k),add(one,add(k,k))),div(x2,add(one,x2))))
artratio=sub(one,div(one,add(k,div(one,two))))
P["artanh"]=series(x,mul(x2,artratio))
u=div(sub(x,one),add(x,one))
P["ln"]=series(mul(two,u),mul(mul(u,u),artratio))
P["sqrt"]=("iter",(one,),(avg(a,div(x,a)),),a)
hs=add(x2,mul(y,y))
P["hypot"]=("iter",(one,),(avg(a,div(hs,a)),),a)

P["tan"]=div(P["sin"],P["cos"])
P["tanh"]=div(P["sinh"],P["cosh"])
P["sigma"]=div(one,add(one,C("exp",neg(x))))
P["logx"]=div(C("ln",y),C("ln",x))
P["pow"]=C("exp",mul(C("ln",x),y))
P["arcsin"]=mul(two,C("arctan",div(x,add(one,C("sqrt",sub(one,x2))))))
P["arccos"]=sub(C("arcsin",one),C("arcsin",x))
P["arcosh"]=C("ln",add(x,C("sqrt",sub(x2,one))))
P["arsinh"]=C("artanh",C("sin",C("arctan",x)))

# arsinh: replace with the earlier stage route below if found; count is marked separately.
def expand(e):
 # Expand call by substituting only input variables, then recursively expand.
 h=e[0]
 if h=="call":
  body=expand(P[e[1]])
  args={"x":expand(e[2])}
  if len(e)>3:args["y"]=expand(e[3])
  return subst_call(body,args)
 if h=="iter":
  return ("iter",tuple(expand(q) for q in e[1]),tuple(expand(q) for q in e[2]),expand(e[3]))
 if len(e)==1:return e
 return (h,)+tuple(expand(c) for c in e[1:])

def subst_call(e,m):
 # Input variables are immutable throughout iteration, so substitution preserves semantics.
 return subst(e,m)

def count(e):
 h=e[0]
 if len(e)==1:return 1
 if h=="iter":return 1+sum(count(q) for q in e[1])+sum(count(q) for q in e[2])+count(e[3])
 if h=="call":
  raise ValueError("unexpanded")
 return 1+sum(count(c) for c in e[1:])

def main():
 mp.mp.dps=30
 out={}
 for n in ALL_OPS:
  e=expand(P[n])
  checks=[]
  # Evaluate symbolic? avoid huge repeated work by evaluating original call tree.
  for xv,yv in [(mp.mpf(1)/3,mp.mpf(2)/3),(mp.mpf(3)/2,mp.mpf(5)/4)]:
   got=evaluate(P[n],{"x":xv,"y":yv})
   want=catalog_value(n,xv,yv)
   if isinstance(want,mp.mpc):continue
   checks.append(abs(got-want)<mp.mpf(10)**-3*(1+abs(want)))
  out[n]={"size":count(e),"expr":show(e),"numeric_check":all(checks),"checks":len(checks)}
  print(n,count(e),all(checks),len(checks))
 json.dump(out,open("discrete_results.json","w"),indent=1,ensure_ascii=False)

def evaluate(e,env):
 h=e[0]
 if len(e)==1:return mp.mpf(1) if h=="1" else env[h]
 if h=="call":
  en={"x":evaluate(e[2],env)}
  if len(e)>3:en["y"]=evaluate(e[3],env)
  return evaluate(P[e[1]],en)
 if h=="iter":
  names=["A","t","k"] if len(e[1])==3 else ["a"]
  en=dict(env)
  en.update(zip(names,[evaluate(q,env) for q in e[1]]))
  # compile arithmetic into closures for speed
  def cl(q):
   hh=q[0]
   if len(q)==1:
    return (lambda en:mp.mpf(1)) if hh=="1" else (lambda en,hh=hh:en[hh])
   if hh=="call":return lambda en,q=q:evaluate(q,en)
   f,g=cl(q[1]),cl(q[2])
   if hh=="sub":return lambda en:f(en)-g(en)
   if hh=="mul":return lambda en:f(en)*g(en)
   if hh=="div":return lambda en:f(en)/g(en)
   raise ValueError(hh)
  fs=[cl(q) for q in e[2]]
  for i in range(120):
   vals=[f(en) for f in fs]
   en.update(zip(names,vals))
   if names==["a"] and abs(vals[0]-en["a"])==0:pass
  return cl(e[3])(en)
 f,g=evaluate(e[1],env),evaluate(e[2],env)
 return {"sub":lambda:f-g,"mul":lambda:f*g,"div":lambda:f/g}[h]()

if __name__=="__main__":main()
