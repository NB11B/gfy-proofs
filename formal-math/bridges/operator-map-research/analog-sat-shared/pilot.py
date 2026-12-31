from shared import *
data=json.load(open(BASE+"instances.json"))
n=int(sys.argv[1]); k=int(sys.argv[2])
inst=data[str(n)]["instances"][k]
t=time.time()
r=run(n,inst["clauses"],inst["ic_seed"],time_cap=20)
print({key:v for key,v in r.items() if key!="trace"})
print(r["trace"])
print("elapsed",int(time.time()-t))
