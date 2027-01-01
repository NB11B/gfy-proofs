import sys,json,signal,pickle
sys.dont_write_bytecode=True
sys.path.insert(0,"/workspace/research/emergence-engine")
from fractions import Fraction
from series_test import *
import dd_close as d

WORDS=[
 "Fix(takagi_egf; J∘S_2)",
 "Fix(takagi_ogf; J∘S_2)",
 "H(S_2(J2(takagi_ogf)))",
 "J(S_2(J2(takagi_ogf)))",
 "Jq_1/2(S_2(J2(takagi_ogf)))",
]
OUT="/workspace/research/close-verification-remaining"
orig_families=d._build_scale_families
def families(*a,**k):
 return [(label,list(dict.fromkeys(sc))) for label,sc in orig_families(*a,**k)]
d._build_scale_families=families

orig=d._exact_verify_grouped
captured=None
def capture(c_raw,scales,exp_rates_lhs,exp_rates_rhs,r,dx,homog,N,vec):
 global captured
 terms=[]
 idx=0
 for i in range(r+1):
  for sc in scales:
   for rt in exp_rates_lhs:
    for k in range(dx+1):
     terms.append(dict(side="lhs",deriv=i,scale=str(sc),exp_rate=str(rt),x_power=k,coeff=str(vec[idx])))
     idx+=1
 if not homog:
  for rt in exp_rates_rhs:
   for k in range(dx+1):
    terms.append(dict(side="rhs",exp_rate=str(rt),x_power=k,coeff=str(vec[idx])))
    idx+=1
 assert idx==len(vec)
 used={Fraction(t["scale"]) for t in terms if t["side"]=="lhs" and Fraction(t["coeff"])}
 if len(used)<2:
  return False
 ok=orig(c_raw,scales,exp_rates_lhs,exp_rates_rhs,r,dx,homog,N,vec)
 if ok:
  captured=dict(r=r,scales=list(map(str,scales)),cols=len(terms),terms=terms)
 return ok
d._exact_verify_grouped=capture

def timeout(*args):
 raise TimeoutError()

if __name__=="__main__":
 v.init()
 d._init_worker(276,260,v.SEEDS)
 records={}
 for l in open(v.BASE+"/bridges_results.jsonl"):
  r=json.loads(l)
  if r.get("word") in WORDS:records[r["word"]]=r
 signal.signal(signal.SIGALRM,timeout)
 with open(OUT+"/trivial_retry_results.jsonl","w") as rf,open(OUT+"/trivial_retry_equations.jsonl","w") as ef:
  for w in WORDS:
   captured=None
   try:
    signal.alarm(60)
    res=d.verify_case_close(records[w])
    signal.alarm(0)
    res.pop("elapsed_s",None)
    if res["status"]=="counterexample":
     res["status"]="not_found_in_bounded_search"
   except TimeoutError:
    captured=None
    res=dict(word=w,status="timeout")
   finally:
    signal.alarm(0)
   rf.write(json.dumps(res,ensure_ascii=False)+"\n");rf.flush()
   if res["status"]=="confirmed":
    assert captured is not None
    e=dict(word=w,group="retry",seed=records[w]["seed"],prep=res["prep"],**captured)
    ef.write(json.dumps(e,ensure_ascii=False)+"\n");ef.flush()
   print(json.dumps(res,ensure_ascii=False),flush=True)
