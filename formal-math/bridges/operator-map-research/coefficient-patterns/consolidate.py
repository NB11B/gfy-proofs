#!/usr/bin/env python3
"""Verify open_7_predicted.jsonl (1 word), consolidate all open-129 results, and print summary stats."""
import json
import os
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from math import factorial, gcd, lcm

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/close-verification-remaining")

import dd_close as d
import integercheck as ic
from series_ops import make_seeds

OUT = "/workspace/research/coefficient-patterns"
N_USE = 260

# Verify open_7_predicted.jsonl if not already verified
eq7 = [json.loads(l) for l in open(f"{OUT}/open_7_predicted.jsonl") if l.strip()]
res7_path = f"{OUT}/open_7_gmp_results.jsonl"
if eq7 and not os.path.exists(res7_path):
    e = eq7[0]
    n_work = N_USE + max(16, e["r"] + 2)
    seeds = make_seeds(n_work)
    d._init_worker(n_work, N_USE, seeds)
    t0 = time.monotonic()
    fps = d.eval_word(e["word"])
    D, H, prep, scales, nz = ic.build_h(e, fps)
    fac = factorial(N_USE - 1)
    den = 1
    for rt in H:
        den = lcm(den, rt.denominator)
    qden = den ** (N_USE - 1)
    p = subprocess.Popen(
        [f"{OUT}/gmpconv_big"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    )
    p.stdin.write(f"1\n{len(H)}\n")
    for rt, h in H.items():
        content = 0
        for x in h:
            if x:
                content = gcd(content, x)
                if content == 1:
                    break
        hh = [x // content for x in h] if content > 1 else h
        content = content if content > 1 else 1
        if rt == 0:
            ex = [fac * qden * content] + [0] * (N_USE - 1)
        else:
            num, q = rt.numerator, rt.denominator
            rd = den // q
            fn = 1
            ex = []
            for n in range(N_USE):
                if n: fn *= n
                ex.append((fac // fn) * (num ** n) * (q ** (N_USE - 1 - n)) * (rd ** (N_USE - 1)) * content)
        for arr in (hh, ex):
            p.stdin.write("\n".join(format(x, "x") for x in arr) + "\n")
    p.stdin.close()
    out_line = p.stdout.readline().strip()
    rc = p.wait()
    assert rc == 0 and out_line, f"gmpconv_big failed rc={rc}"
    cs, bad, width = map(int, out_line.split())
    m = dict(
        word=e["word"], N=N_USE, r=e["r"], dx=e["dx"],
        n_nonzero=len(e["terms"]), grid_cols=e["grid_cols"],
        scales=sorted(map(str, scales)), prep_ok=(prep == e["prep"]),
        nontrivial=bool(nz and len(scales) >= 2),
        first_nonzero=None if bad < 0 else bad,
        ok=(bad < 0 and prep == e["prep"] and bool(nz and len(scales) >= 2)),
        elapsed_s=round(time.monotonic() - t0, 2),
    )
    with open(res7_path, "w") as f:
        f.write(json.dumps(m, ensure_ascii=False) + "\n")
    print("Verified open_7:", m, flush=True)

# Consolidate all GMP results on open 129
gmp_by_word = {}
for fname in ["open_129_gmp_results.jsonl", "open_20_gmp_results.jsonl", "open_7_gmp_results.jsonl"]:
    p = f"{OUT}/{fname}"
    if os.path.exists(p):
        for l in open(p):
            if l.strip():
                r = json.loads(l)
                gmp_by_word[r["word"]] = r

eq_by_word = {}
for fname in ["open_129_predicted.jsonl", "open_27_predicted.jsonl", "open_7_predicted.jsonl"]:
    p = f"{OUT}/{fname}"
    if os.path.exists(p):
        for l in open(p):
            if l.strip():
                e = json.loads(l)
                eq_by_word[e["word"]] = e

open_129 = json.load(open(f"{OUT}/open_129.json"))
closed = []
pred_only = []
unsolved = []

for rec in open_129:
    w = rec["word"]
    gm = gmp_by_word.get(w)
    if gm and gm["ok"]:
        closed.append({**rec, "gmp": gm})
    elif w in eq_by_word:
        pred_only.append({**rec, "pred_meta": {k: eq_by_word[w][k] for k in ("r", "dx", "grid_cols", "n_scales", "n_nonzero_lhs", "n_nonzero_rhs")}})
    else:
        unsolved.append(rec)

print(f"\n=== CONSOLIDATED OPEN-129 STATUS ===")
print(f"GMP-verified closed on N=260: {len(closed)}/129")
print(f"Predicted (GMP pending/running): {len(pred_only)}/129")
print(f"Unsolved (symbolic nullspace timeout): {len(unsolved)}/129")

print("\nClosed by pred_class:", Counter(x["pred_class"] for x in closed))
print("Closed by seed:", Counter(x["seed"] for x in closed))
print("Closed by depth:", Counter(x["depth"] for x in closed))

if pred_only:
    print("\nPredicted (GMP pending):")
    for x in pred_only:
        print(" ", x["word"], x["pred_meta"])

print("\nUnsolved (6 words):")
for x in unsolved:
    print(" ", x["word"], "|", x["pred_class"], "| pred=", x["pred_shape"])

# Save consolidated files
with open(f"{OUT}/open_129_closed_results.jsonl", "w") as f:
    for x in sorted(closed, key=lambda z: z["word"]):
        f.write(json.dumps(x, ensure_ascii=False) + "\n")

with open(f"{OUT}/open_129_closed_equations.jsonl", "w") as f:
    for x in sorted(closed, key=lambda z: z["word"]):
        f.write(json.dumps(eq_by_word[x["word"]], ensure_ascii=False) + "\n")

summary = {
    "total_open": 129,
    "closed_gmp_verified": len(closed),
    "predicted_pending_gmp": len(pred_only),
    "unsolved_timeout": len(unsolved),
    "new_grand_total_confirmed": 814 + len(closed),
    "grand_total_words": 943,
    "closed_by_pred_class": dict(Counter(x["pred_class"] for x in closed)),
    "closed_by_seed": dict(Counter(x["seed"] for x in closed)),
    "closed_by_depth": dict(Counter(x["depth"] for x in closed)),
    "closed_words": sorted(x["word"] for x in closed),
    "pending_gmp_words": [x["word"] for x in pred_only],
    "unsolved_words": [x["word"] for x in unsolved],
}
with open(f"{OUT}/open_129_summary.json", "w") as f:
    json.dump(summary, f, indent=2, ensure_ascii=False)

# Also print notable stats on the closed 122/123 (min/max r, dx, grid_cols, n_nonzero)
rs = [x["gmp"]["r"] for x in closed]
dxs = [x["gmp"]["dx"] for x in closed]
nzs = [x["gmp"]["n_nonzero"] for x in closed]
grids = [x["gmp"]["grid_cols"] for x in closed]
print(f"\nClosed equations stats: r in [{min(rs)}, {max(rs)}], dx in [{min(dxs)}, {max(dxs)}], nonzero in [{min(nzs)}, {max(nzs)}], grid_cols in [{min(grids)}, {max(grids)}]")
print("Count of closed words with grid_cols > 236 (exceeding N=260 search cap):", sum(1 for g in grids if g > 236), "/", len(closed))
print("Count of closed words with r > 8:", sum(1 for r in rs if r > 8), "/", len(closed))
print("Count of closed words with dx > 10:", sum(1 for dx in dxs if dx > 10), "/", len(closed))
print("Reopened 4 trivial words status:")
for w in ["Fix(takagi_ogf; J∘S_2)", "H(S_2(J2(takagi_ogf)))", "J(S_2(J2(takagi_ogf)))", "Jq_1/2(S_2(J2(takagi_ogf)))"]:
    gm = gmp_by_word.get(w)
    print(f"  {w}: ok={gm['ok'] if gm else None}, r={gm['r'] if gm else None}, dx={gm['dx'] if gm else None}, scales={gm['scales'] if gm else None}, nz={gm['n_nonzero'] if gm else None}")
