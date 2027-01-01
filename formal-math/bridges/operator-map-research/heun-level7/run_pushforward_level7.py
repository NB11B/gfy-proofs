#!/usr/bin/env python3
"""Phase 2 (Pushforward, Level 7): Run all 5 preregistered Gamma_0(7) targets through
engine_general.py (Family D, Weyl algebra Q(t_7)<D_{t_7}>), 15 operator words each,
exact rational verification on N_CHECK = 155 terms."""
import json
import sys
import time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "/workspace/research/structure-universality")
from engine_general import (
    x, ExpRat, OreOp,
    apply_word_dilation, pushforward_dilation, verify_dilation_eq,
)

def ode_list_to_OreOp(str_list):
    t = sp.Symbol('t')
    terms = {}
    for j, s in enumerate(str_list):
        expr = sp.sympify(s).subs(t, x)
        if expr != 0:
            terms[(j, Fraction(1))] = ExpRat.const(expr)
    return OreOp(terms)

words = [
    ["D"],
    ["J"],
    ["J2"],
    ["Mx"],
    ["Mx", "H"],
    ["Fix:Mx"],
    ["Fix:J"],
    ["Fix:J2"],
    ["D", "Fix:J"],
    ["J", "Fix:Mx"],
    ["Mx", "Fix:J"],
    ["D", "D"],
    ["S_1/2"],
    ["Jq_1/2"],
    ["Fix:Jq_1/2"],
]

with open("/workspace/research/heun-level7/odes_level7.json") as f:
    odes = json.load(f)
with open("/workspace/research/heun-level7/series_level7.json") as f:
    series_raw = json.load(f)

N_SEED = 170
N_CHECK = 155
order_keys = ["L7_T1_F7", "L7_T2_Delta7", "L7_T3_b7", "L7_T4_E4", "L7_T5_E2"]

t0 = time.time()
out_path = "/workspace/research/heun-level7/pushforward_level7.jsonl"
open(out_path, "w").close()

total_passed = 0
total_words = 0

for name in order_keys:
    ts = time.time()
    f0 = [Fraction(int(v)) for v in series_raw[name]]
    L0 = ode_list_to_OreOp(odes[name]["coeffs"])
    R0 = ExpRat.zero()
    ok0, nz0, mo0 = verify_dilation_eq(L0, R0, f0, N_SEED)
    assert ok0, f"{name} seed failed: {nz0}"
    passed = 0
    for w in words:
        tw = time.time()
        Lw, Rw = pushforward_dilation(L0, R0, w)
        fw = apply_word_dilation(f0, w)
        ok, nz, mo = verify_dilation_eq(Lw, Rw, fw, N_CHECK)
        assert ok, f"{name} word {w} failed: {nz}"
        passed += 1
        total_passed += 1
        total_words += 1
        rec = {
            "target": name,
            "word": w,
            "ok": ok,
            "n_check": N_CHECK,
            "max_order": mo,
            "elapsed_s": round(time.time() - tw, 3),
        }
        with open(out_path, "a") as outf:
            outf.write(json.dumps(rec) + "\n")
    print(f"[{name}] {passed}/{len(words)} words PASSED ({time.time()-ts:.2f}s)")

print(f"TOTAL: {total_passed}/{total_words} PASSED in {time.time()-t0:.2f}s")
