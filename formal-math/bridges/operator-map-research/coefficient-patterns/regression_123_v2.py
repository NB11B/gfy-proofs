#!/usr/bin/env python3
"""Resumable regression: v2 against stored v1 equations, in one persistent process."""
import sys, json, os, time
sys.dont_write_bytecode = True
HERE = "/workspace/research/coefficient-patterns"
sys.path.insert(0, HERE)
OUT = f"{HERE}/regression_123_v2.jsonl"
KEYS = ["word", "seed", "prep", "r", "scales", "cols", "terms"]

def read(path):
    with open(path) as f:
        return [json.loads(l) for l in f if l.strip()]

import ore_engine_v2 as v2

data = read(f"{HERE}/open_129_closed_equations.jsonl")
solvers = {}
for fname, mod, label in [
    ("open_27_predicted.jsonl", "solve_remaining_27", "DomainMatrix (solve_remaining_27)"),
    ("open_7_predicted.jsonl", "solve_last_7", "DomainMatrix (solve_last_7)"),
]:
    for e in read(f"{HERE}/{fname}"):
        solvers[e["word"]] = (mod, label)

done = {e["word"] for e in read(OUT) if e.get("stored_eq_v2")} if os.path.exists(OUT) else set()
default = v2.left_nullvector_sympy
pending = sorted([i for i, e in enumerate(data) if e["word"] not in done], key=lambda i: data[i].get("predict_s", 0))
if len(sys.argv) > 1:
    pending = [i for i in pending if i == int(sys.argv[1])]
for idx in pending:
    stored = data[idx]
    w = stored["word"]
    mod, label = solvers.get(w, (None, "default"))
    if mod:
        import importlib
        v2.left_nullvector_sympy = importlib.import_module(mod).fast_left_nullvector
    else:
        v2.left_nullvector_sympy = default
    t0 = time.monotonic()
    try:
        b = v2.predict_equation(w)
        diff = [k for k in KEYS if stored[k] != b[k]]
        if diff:
            with open(f"{HERE}/regression_123_v2_diff_{idx}.json", "w") as f:
                json.dump(b, f, ensure_ascii=False)
        rec = {"word": w, "stored_eq_v2": not diff, "different_fields": diff,
               "homogenization_warning": b.get("homogenization_warning"),
               "solver": label, "seconds": round(time.monotonic() - t0, 1)}
        del b
    except Exception as ex:
        rec = {"word": w, "error": repr(ex)}
    with open(OUT, "a") as f:
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    print(json.dumps(rec, ensure_ascii=False), flush=True)

rows = read(OUT)
print(f"DONE: {len({e['word'] for e in rows if e.get('stored_eq_v2')})}/{len(data)} identical; errors={sum('error' in e for e in rows)}", flush=True)
