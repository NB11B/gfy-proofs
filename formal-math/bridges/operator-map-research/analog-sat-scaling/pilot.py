import sys, json, time
sys.dont_write_bytecode = True
from shared import *
data = json.load(open(BASE+"instances.json"))
n = int(sys.argv[1]); k = int(sys.argv[2]); h = F(sys.argv[3]); ms = int(sys.argv[4]); tc = float(sys.argv[5])
inst = [i for i in data[str(n)]["instances"] if True][k]
t0=time.time()
r = run(n, inst["clauses"], inst["ic_seed"], h=h, method="euler", max_steps=ms, time_cap=tc)
tr = r.pop("trace")
print(n, inst["seed"], h, r, "wall", round(time.time()-t0,1))
print([(t["step"], t["live_nodes"], t["precision"], t["unknown_signs"]) for t in tr][::max(1,len(tr)//15)])
