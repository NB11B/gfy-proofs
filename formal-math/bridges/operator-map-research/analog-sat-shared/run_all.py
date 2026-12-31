from shared import *
from multiprocessing import Pool

def work(prev):
    data = json.load(open(BASE+"instances.json"))
    n = prev["n"]
    inst = next(i for i in data[str(n)]["instances"] if i["seed"] == prev["seed"])
    r = run(n, inst["clauses"], inst["ic_seed"], h=F(prev["h"]), method=prev["method"], time_cap=20)
    r.update(n=n, seed=prev["seed"], method=prev["method"], h=prev["h"],
             previous_status=prev["status"], previous_steps=prev["steps"])
    return r

if __name__ == "__main__":
    prev = [json.loads(l) for l in open(BASE+"exact_results.jsonl")]
    with Pool(6) as pool, open("results.jsonl","w") as f:
        for r in pool.imap(work, prev):
            f.write(json.dumps(r)+"\n"); f.flush()
            print(r["n"],r["seed"],r["method"],r["h"],r["previous_status"],r["previous_steps"],
                  "->",r["status"],r["steps"],"nodes",r["live_nodes"],"precision",r["precision"],flush=True)
