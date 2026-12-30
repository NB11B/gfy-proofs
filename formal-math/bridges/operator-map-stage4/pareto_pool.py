#!/usr/bin/env python3
"""Pareto enumeration: retain, for each exact fingerprint, every inclusion-minimal
operator set. Operator sets never shrink upward through a tree."""
import time, ast
from fractions import Fraction
from pathlib import Path
import enumerate_stage4 as E

A = [("2","3"),("3","2"),("1/2","3/2"),("-1/2","2"),("5/3","7/5"),("-3/2","-1/3"),
 ("7/2","-5/4"),("3/5","2/7"),("2","0"),("0","2"),("1","1"),("-1","-1"),("0","0"),
 ("3","-3"),("1","2"),("2","1"),("-2","-2"),("4","0"),("0","-3"),("-4","1")]
B = A
C = [("2","3","5"),("3","5","2"),("1/2","4","3/2"),("-1/3","2","7/5"),("5/3","7","-1/2"),
 ("7/2","1","3/7"),("1","2","0"),("0","1","2"),("1","1","1"),("-2","3","-1"),
 ("2","2","2"),("0","0","1"),("1","0","0"),("-1","1","-3"),("3","4","-2")]

def make(vars,pts):
 return [{**{"1":Fraction(1),"2":Fraction(2)},**{v:Fraction(z) for v,z in zip(vars,p)}} for p in pts]

GRIDS={
 "A_1var":(["a","x","1","2"],make(["a","x"],A),3),
 "B_coupled_2var":(["a","b"],make(["a","b"],B),3),
 "C_accum_rec":(["t","n","x","1","2"],make(["t","n","x"],C),2),
}

class Pool:
 def __init__(self, leaves, g, max_size):
    self.levels={s:{} for s in range(max_size+1)}
    self.raw={s:0 for s in range(max_size+1)}
    for name in leaves:
        fp=tuple(p[name] for p in g)
        uv=frozenset() if name in ("1","2") else frozenset([name])
        self.add(0,("leaf",name),frozenset(),uv,fp)
    for s in range(1,max_size+1):
        for h, items in self.levels[s-1].items():
          for node,ops,uv,fp in items.values():
            for u in E.UNARY_OPS:
                self.raw[s]+=1
                nfp=tuple(E.eval_u_rat(u,v) for v in fp)
                self.add(s,("u",u,node),ops|{u},uv,nfp)
        for i in range(s):
            j=s-1-i
            L=list(self.levels[i].items()); R=list(self.levels[j].items())
            for li,(lh,litems) in enumerate(L):
              for ri,(rh,ritems) in enumerate(R):
                for n1,o1,u1,f1 in litems.values():
                  for n2,o2,u2,f2 in ritems.values():
                    for b in E.BINARY_OPS:
                      if b in E.BIN_COMM and (i>j or (i==j and li>ri)): continue
                      self.raw[s]+=1
                      nfp=tuple(E.eval_b_rat(b,a,c) for a,c in zip(f1,f2))
                      self.add(s,("b",b,n1,n2),o1|o2|{b},u1|u2,nfp)

 def add(self,s,node,ops,uv,fp):
    if all(v is None for v in fp): return
    lvl=self.levels[s]
    d=lvl.setdefault(fp,{})
    for old in d:
        if old<=ops: return
    for old in list(d):
        if ops<old: del d[old]
    d[ops]=(node,frozenset(ops),frozenset(uv),fp)

 def lookup(self,fp,min_size=1,max_size=None):
    out=[]
    for s,l in self.levels.items():
      if s<min_size or (max_size is not None and s>max_size): continue
      for node,ops,uv,f in l.get(fp,{}).values():
        out.append((node,s,ops,uv))
    return out

def parse(expr):
 def cv(n):
  if isinstance(n,ast.Call):
   args=[cv(a) for a in n.args]
   return ("u",n.func.id,args[0]) if len(args)==1 else ("b",n.func.id,args[0],args[1])
  if isinstance(n,ast.Constant): return ("leaf",str(n.value))
  if isinstance(n,ast.Name): return ("leaf",n.id)
  raise ValueError(expr)
 return cv(ast.parse(expr,mode="eval").body)

if __name__=="__main__":
 for fam,(leaves,g,m) in GRIDS.items():
  t=time.time(); p=Pool(leaves,g,m)
  print(fam,{s:(len(p.levels[s]),sum(len(d) for d in p.levels[s].values())) for s in p.levels},round(time.time()-t,2),flush=True)
