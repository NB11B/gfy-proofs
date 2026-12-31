import json, math, collections
import numpy as np
rows=[json.loads(l) for l in open('float_results.jsonl')]
by=collections.defaultdict(list)
for r in rows: by[r['n']].append(r)
ns=sorted(by)
def r2(y,yh):
    ss=np.sum((y-yh)**2); tot=np.sum((y-np.mean(y))**2); return 1-ss/tot
def q(f,p):
    return np.array([np.quantile([f(x) for x in by[n]],p) for n in ns])
out={}
# log2 max a: compare linear-in-n (=> a exponential) vs logarithmic (=> a polynomial) vs constant
for p,lab in ((0.5,'median'),(0.9,'p90'),(1.0,'max')):
    y=q(lambda x:x['log2_max_a'],p)
    for lo in (6,20,30):
        sel=np.array([n>=lo for n in ns]); x=np.array(ns,float)[sel]; yy=y[sel]
        b,a=np.polyfit(x,yy,1); lin=r2(yy,a+b*x)
        bl,al=np.polyfit(np.log(x),yy,1); lg=r2(yy,al+bl*np.log(x))
        print(f'log2maxa {lab} n>={lo}: linear {a:.3f}+{b:.4f} n (a ~ 2^({b:.4f} n)) R2={lin:.3f} | log {al:.3f}+{bl:.3f} ln n R2={lg:.3f} | range {yy.min():.2f}..{yy.max():.2f}')
# analog time: power vs exp, and log-time vs n
for name,f in (('t',lambda x:x['t_end']),('steps',lambda x:max(x['steps'],1)),('dpll_dec',lambda x:x['dpll']['decisions']),('dpll_conf',lambda x:max(x['dpll']['conflicts'],0.5))):
  for p,lab in ((0.5,'median'),(0.9,'p90')):
    y=q(f,p)
    for lo in (6,20,30):
        sel=np.array([n>=lo for n in ns]); x=np.array(ns,float)[sel]; yy=y[sel]
        b,la=np.polyfit(np.log(x),np.log(yy),1)
        k,lc=np.polyfit(x,np.log(yy),1)
        # AIC-like: residual sum squares on log scale, same #params -> compare directly
        rp=np.sum((np.log(yy)-la-b*np.log(x))**2); re=np.sum((np.log(yy)-lc-k*x)**2)
        print(f'{name} {lab} n>={lo}: power n^{b:.2f} R2={r2(np.log(yy),la+b*np.log(x)):.3f} sse={rp:.3f} | exp 2^({k/math.log(2):.4f} n) R2={r2(np.log(yy),lc+k*x):.3f} sse={re:.3f}')
