#!/usr/bin/env python3
"""Generate operator certificates for all 120 modular-bridge words (8 objects x 15 words)."""
import json
from fractions import Fraction
import sympy as sp
from cert_gen_lib import x, ExpRat, OreOp, step_v2_cert, write_dil_cert

def ode_list_to_OreOp(str_list):
    t = sp.Symbol('t')
    terms = {}
    for j, s in enumerate(str_list):
        expr = sp.sympify(s).subs(t, x)
        if expr != 0:
            terms[(j, Fraction(1))] = ExpRat.const(expr)
    return OreOp(terms)

with open("/workspace/research/modular-bridge/odes.json") as f:
    odes = json.load(f)

seeds_map = {
    "M1_y_E4_quarter": (ode_list_to_OreOp(odes["y_E4_quarter"]), ExpRat.zero()),
    "M2_E4":           (ode_list_to_OreOp(odes["E4"]), ExpRat.zero()),
    "M3_E6":           (ode_list_to_OreOp(odes["E6"]), ExpRat.zero()),
    "M4_E2":           (ode_list_to_OreOp(odes["E2"]), ExpRat.zero()),
    "M5_Sigma1_inhom": (ode_list_to_OreOp(odes["E2"]), ExpRat.const(sp.Rational(1, 24))),
    "M6_theta3_sq":    (ode_list_to_OreOp(odes["theta3_sq"]), ExpRat.zero()),
    "M7_eta_sq_ps":    (ode_list_to_OreOp(odes["eta_sq_ps"]), ExpRat.zero()),
    "M8_Delta":        (ode_list_to_OreOp(odes["Delta"]), ExpRat.zero()),
}

out_path = "/workspace/research/cgmp-proofs/certs/modular_bridge.cert"
count = 0
with open("/workspace/research/modular-bridge/results.jsonl") as f, open(out_path, "w") as out:
    for line in f:
        rec = json.loads(line)
        obj = rec["object"]
        L0, R0 = seeds_map[obj]
        for wrec in rec["words"]:
            word = wrec["word"]
            L, R = L0, R0
            all_steps = []
            for op in word:
                L, R, _, _, st = step_v2_cert(L, R, False, Fraction(0), op)
                all_steps.extend(st)
            cid = f"{obj}__" + "_".join(word)
            write_dil_cert(out, cid, obj, L0, R0, all_steps, L, R)
            count += 1
print(f"Generated {count} modular-bridge certificates -> {out_path}")
