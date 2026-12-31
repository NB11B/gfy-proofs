import sys, json, time
sys.dont_write_bytecode = True
from shared import *
data = json.load(open(BASE+"instances.json"))
n = int(sys.argv[1]); k = int(sys.argv[2]); h = F(sys.argv[3]); ms = int(sys.argv[4]); tc = float(sys.argv[5])
inst = data[str(n)]["instances"][k]
var, c = E.build(n, inst["clauses"])
orig_cert = None
# monkeypatch: capture signs by wrapping evaluate
log = []
orig_eval = DAG.evaluate
def ev(self, p):
    iv = orig_eval(self, p)
    log.append(p)
    return iv
DAG.evaluate = ev
t0=time.time()
r = run(n, inst["clauses"], inst["ic_seed"], h=h, method="euler", max_steps=ms, time_cap=tc)
tr = r.pop("trace")
print(n, inst["seed"], h, {x:r[x] for x in r}, "wall", round(time.time()-t0,1), "evals", len(log), "maxp", max(log))
print([(t["step"], t["live_nodes"], t["precision"], t["unknown_signs"]) for t in tr][::max(1,len(tr)//20)])
