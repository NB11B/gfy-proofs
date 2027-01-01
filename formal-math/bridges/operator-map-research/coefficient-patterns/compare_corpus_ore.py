#!/usr/bin/env python3
"""Compare ore_engine predictions vs corpus.jsonl on all 78 corpus words, and check open_20_gmp_results."""
import json
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import ore_engine as oe

OUT = "/workspace/research/coefficient-patterns"

# 1. Check open_20_gmp_results
r20 = [json.loads(l) for l in open(f"{OUT}/open_20_gmp_results.jsonl") if l.strip()]
print(f"open_20_gmp_results: {len(r20)}/20, passed={sum(1 for r in r20 if r['ok'])}")

# 2. Compare corpus vs ore_engine on the 19 non-identical words
corpus = [json.loads(l) for l in open(f"{OUT}/corpus.jsonl") if l.strip()]
diffs = []
for ce in corpus:
    pe = oe.predict_equation(ce["word"])
    c_map = {(t["side"], t.get("deriv"), t.get("scale"), t["exp_rate"], t["x_power"]): t["coeff"] for t in ce["nonzero_terms"]}
    p_map = {(t["side"], t.get("deriv"), t.get("scale"), t["exp_rate"], t["x_power"]): t["coeff"] for t in pe["terms"]}
    if c_map != p_map:
        c_dx = max(t["x_power"] for t in ce["nonzero_terms"])
        p_dx = max(t["x_power"] for t in pe["terms"])
        c_sc = len({t["scale"] for t in ce["nonzero_terms"] if t["side"] == "lhs"})
        p_sc = len({t["scale"] for t in pe["terms"] if t["side"] == "lhs"})
        diffs.append((ce["word"], ce["r"], c_dx, c_sc, len(c_map), pe["r"], p_dx, p_sc, len(p_map)))

print(f"\nNon-identical corpus vs ore_engine ({len(diffs)}/78):")
for w, cr, cdx, csc, cnz, pr, pdx, psc, pnz in diffs:
    print(f"  {w:42s} | corpus:(r={cr},dx={cdx},sc={csc},nz={cnz:3d}) | ore:(r={pr},dx={pdx},sc={psc},nz={pnz:3d})")
