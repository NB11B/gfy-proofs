#!/usr/bin/env python3
import sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/coefficient-patterns")
sys.path.insert(0, "/workspace/research/cgmp-proofs")
sys.path.insert(0, "/workspace/research/formal-completion")

from ore_engine_v2 import x, ExpRat, OreOp, frac_to_sp
from solve_diff18 import load_certs, load_claims

certs = load_certs("/workspace/research/cgmp-proofs/certs/corpus_78.cert")
claims = load_claims("/workspace/research/cgmp-proofs/certs/corpus_78.claims")

rem6 = [
    "saved_close_13__Fix(cantor_ogf_Jq_1/3_S_1/3)",
    "saved_close_17__Fix(cantor_ogf_Jq_1/3_S_1/3^2)",
    "saved_close_21__Fix(Fix(cantor_egf_Jq_1/3)_J)",
    "saved_close_22__Fix(cantor_ogf_Jq_1/2)",
    "sampled_55__Fix(cantor_ogf_Jq_1/3)",
    "sampled_67__Fix(Fix(cantor_egf_Mx)_J)",
]

for cid in rem6:
    print("=========================================")
    print(cid)
    c = certs[cid]
    for st in c['steps']:
        print(" ", st['header'], "B terms:", sorted(st['B'].terms.keys()), "A terms:", sorted(st['A'].terms.keys()))
    pL, cL = c['L'], claims[cid]['L']
    print("  PROVED keys:", sorted(pL.terms.keys()))
    print("  STORED keys:", sorted(cL.terms.keys()))
    # For sampled_67 and saved_close_21, check why try_left_div_D failed by printing highest D terms
    if cid in ("sampled_67__Fix(Fix(cantor_egf_Mx)_J)", "saved_close_21__Fix(Fix(cantor_egf_Jq_1/3)_J)"):
        pmax = max(k[0] for k in pL.terms)
        smax = max(k[0] for k in cL.terms)
        print("  PROVED top D:", {k: {str(r): str(v) for r, v in pL.terms[k].terms.items()} for k in pL.terms if k[0] == pmax})
        print("  STORED top D:", {k: {str(r): str(v) for r, v in cL.terms[k].terms.items()} for k in cL.terms if k[0] == smax})
