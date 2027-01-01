import faulthandler,pickle,json,signal
faulthandler.dump_traceback_later(10,repeat=True)
import fastcheck as f
cache=pickle.load(open("series.pkl","rb"))
eqs=[json.loads(l) for l in open(f.v.BASE+"/dd_close_equations.jsonl") if l.strip()]
e=eqs[20]
print(f.check(e,cache[e["word"]]),flush=True)
