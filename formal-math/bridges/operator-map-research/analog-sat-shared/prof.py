from shared import *
import cProfile, pstats
data=json.load(open(BASE+"instances.json"))
inst=data["6"]["instances"][0]
cProfile.run('r=run(6,inst["clauses"],inst["ic_seed"],max_steps=5)', '/tmp/prof')
pstats.Stats('/tmp/prof').strip_dirs().sort_stats('cumtime').print_stats(20)
print({k:v for k,v in r.items() if k!='trace'})
print(r['trace'])
