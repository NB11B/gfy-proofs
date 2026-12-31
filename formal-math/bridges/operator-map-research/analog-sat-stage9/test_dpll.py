from satcommon import *
import itertools, time
bad=0; tot=0
for n in range(3,11):
    t0=time.time()
    for s in range(60):
        cl = gen_instance(n, 1000*n+s)
        brute = any(satisfied(cl, a) for a in itertools.product((1,-1), repeat=n))
        st = dpll_stats(n, cl)
        tot+=1
        if brute != st['sat'] or (st['sat'] and not satisfied(cl, st['solution'])):
            bad+=1
    print(n, tot, bad, round(time.time()-t0,2), flush=True)
