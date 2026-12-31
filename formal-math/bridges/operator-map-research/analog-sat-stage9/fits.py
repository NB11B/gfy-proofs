import json, math, statistics as st, collections
import numpy as np
rows=[json.loads(l) for l in open('float_results.jsonl')]
by=collections.defaultdict(list)
for r in rows: by[r['n']].append(r)
ns=sorted(by)
def series(f, q=0.5):
    out=[]
    for n in ns:
        v=sorted(f(x) for x in by[n])
        out.append(float(np.quantile(v,q)))
    return np.array(out)
metrics={
 'analog_time_t': lambda x: x['t_end'],
 'log2_max_a': lambda x: x['log2_max_a'],
 'rk_accepted_steps': lambda x: x['steps'],
 'rk_rhs_evals': lambda x: x['nfev'],
 'dpll_decisions': lambda x: x['dpll']['decisions'],
 'dpll_conflicts': lambda x: x['dpll']['conflicts'],
 'dpll_nodes': lambda x: x['dpll']['nodes'],
}
def r2(y, yhat):
    ss=np.sum((y-yhat)**2); tot=np.sum((y-np.mean(y))**2)
    return 1-ss/tot if tot>0 else float('nan')
def fit(nsel, y, logscale):
    x=np.array(nsel,float); y=np.array(y,float)
    res={}
    # polynomial in n: y = c n^b  (fit log y vs log n) -- only if all y>0
    if np.all(y>0):
        b,la=np.polyfit(np.log(x), np.log(y),1)
        res['power']=dict(b=b, c=math.exp(la), r2=r2(np.log(y), la+b*np.log(x)))
        # exponential y = c e^{k n}
        k,lc=np.polyfit(x, np.log(y),1)
        res['exp']=dict(k=k, base2=k/math.log(2), c=math.exp(lc), r2=r2(np.log(y), lc+k*x))
    # linear y = a + b n
    b,a=np.polyfit(x,y,1)
    res['linear']=dict(a=a,b=b,r2=r2(y,a+b*x))
    # quadratic
    p=np.polyfit(x,y,2)
    res['quad']=dict(p=list(p), r2=r2(y,np.polyval(p,x)))
    return res
summary={}
for name,f in metrics.items():
    for q,lab in ((0.5,'median'),(0.9,'p90')):
        y=series(f,q)
        for rng,lo in (('all',6),('n>=20',20),('n>=30',30)):
            sel=[i for i,n in enumerate(ns) if n>=lo]
            summary[(name,lab,rng)]=fit([ns[i] for i in sel], y[sel], True)
for key,res in summary.items():
    s=' | '.join(f"{k}: " + ', '.join(f'{kk}={vv:.4g}' if not isinstance(vv,list) else f'{kk}={[round(z,4) for z in vv]}' for kk,vv in v.items()) for k,v in res.items())
    print(key, s)
json.dump({'|'.join(k):v for k,v in summary.items()}, open('fits.json','w'), indent=1)
