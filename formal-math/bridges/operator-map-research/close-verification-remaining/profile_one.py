import cProfile,pstats,pickle,json
import fastcheck as f
cache=pickle.load(open("series.pkl","rb"))
eqs=[json.loads(l) for l in open(f.v.BASE+"/dd_close_equations.jsonl") if l.strip()]
e=eqs[20]
print(e["word"],flush=True)
p=cProfile.Profile()
p.enable()
res=f.check(e,cache[e["word"]])
p.disable()
print(res,flush=True)
pstats.Stats(p).sort_stats("cumtime").print_stats(30)
