import sys, json, time
sys.dont_write_bytecode=True
sys.path.insert(0,'/workspace/research/emergence-engine')
from fractions import Fraction
import verify_close as v
import dd_close as d

cache={}
def build(w):
 if w in cache: return cache[w]
 if w in v.SEEDS:
  out=v.SEEDS[w]
 elif w.startswith('Fix(') and w.endswith(')'):
  inner=w[4:-1]; depth=0; sp=-1
  for i,ch in enumerate(inner):
   if ch=='(': depth+=1
   elif ch==')': depth-=1
   elif ch==';' and depth==0:
    sp=i; break
  g=build(inner[:sp].strip())
  op=inner[sp+1:].strip()
  out=d.fast_op_Fix(g,op)
  ag=v.FIX[op](out)
  assert v.fps_add(g,ag)==out, (w,'fixed point identity')
  assert v.FIX[op](v.SEEDS['1']) is not None
 else:
  lp=w.index('(')
  out=v.ATOM[w[:lp]](build(w[lp+1:-1]))
 cache[w]=out
 return out

def pending():
 done=set()
 for l in open('/workspace/research/emergence-engine/verify_close.log'):
  if l.startswith(('PASS ','FAIL ')):
   done.add(l.split(' held ')[0].split(' ',2)[2])
 eqs=[json.loads(l) for l in open('/workspace/research/emergence-engine/dd_close_equations.jsonl') if l.strip()]
 return [e for e in eqs if e['word'] not in done]

if __name__=='__main__':
 t=time.monotonic()
 v.init()
 print('seeds',round(time.monotonic()-t,3),flush=True)
 import pickle
 for e in pending():
  t=time.monotonic()
  out=build(e['word'])
  print(e['word'],round(time.monotonic()-t,3),'bits',max(abs(x.numerator).bit_length()+x.denominator.bit_length() for x in out.coeffs),flush=True)
 with open('series.pkl','wb') as f: pickle.dump(cache,f)
