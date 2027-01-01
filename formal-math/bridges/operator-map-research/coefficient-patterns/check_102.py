
import json
from fractions import Fraction

OUT = "/workspace/research/coefficient-patterns"
eqs = [json.loads(l) for l in open(f"{OUT}/open_129_predicted.jsonl") if l.strip()]
print(f"Loaded {len(eqs)} predicted open-129 equations")
by_size = sorted(eqs, key=lambda e: (e["r"], len(e["terms"]), max(abs(int(t["coeff"])).bit_length() for t in e["terms"])), reverse=True)
print("Top 15 largest equations:")
for e in by_size[:15]:
    mb = max(abs(int(t["coeff"])).bit_length() for t in e["terms"])
    rates = sorted({t["exp_rate"] for t in e["terms"]})
    print(f"  {e['word']:38s} | r={e['r']:2d} dx={e['dx']:2d} scales={e['n_scales']:2d} nz={len(e['terms']):4d} grid={e['grid_cols']:5d} maxbits={mb:4d} n_rates={len(rates)}")
