#!/usr/bin/env python3
"""Phase 2 (Pushforward): Run all 14 preregistered Gamma_0(N) targets through
engine_general.py (Family D, Weyl algebra Q(t_N)<D_{t_N}>), 15 operator words each,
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

with open("/workspace/research/preregistered/odes_prereg.json") as f:
    odes = json.load(f)
with open("/workspace/research/preregistered/series_prereg.json") as f:
    series_raw = json.load(f)

N_SEED = 170
N_CHECK = 155

order_keys = [
    "T1_G02_F2", "T2_G02_F2sq", "T3_G02_E4", "T4_G02_Delta2", "T5_G02_E2",
    "T6_G04_th3_4",
    "T7_G03_a", "T8_G03_a2", "T9_G03_b3", "T10_G03_c3t", "T11_G03_E2",
    "T12_G05_F5", "T13_G05_Delta5", "T14_G05_E2",
]

t0 = time.time()
out_path = "/workspace/research/preregistered/pushforward_results.jsonl"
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
    ws = []
    for w in words:
        tw = time.time()
        Lw, Rw = pushforward_dilation(L0, R0, w)
        fw = apply_word_dilation(f0, w)
        ok, nz, mo = verify_dilation_eq(Lw, Rw, fw, N_CHECK)
        assert ok, f"{name} word {w} failed: {nz}"
        passed += 1
        ws.append({
            "word": w,
            "ok": ok,
            "N_checked": N_CHECK,
            "num_terms": len(Lw.terms),
            "order": mo,
            "time_s": round(time.time() - tw, 3),
        })
    total_passed += passed
    total_words += len(words)
    rec = {
        "object": name,
        "seed_order": mo0,
        "seed_N_checked": N_SEED,
        "seed_ok": ok0,
        "words_passed": passed,
        "words_total": len(words),
        "N_check": N_CHECK,
        "time_s": round(time.time() - ts, 2),
        "words": ws,
    }
    with open(out_path, "a") as f_out:
        f_out.write(json.dumps(rec) + "\n")
    print(f"[PUSHFORWARD OK] {name} (order {mo0}): {passed}/{len(words)} words verified on N={N_CHECK} in {rec['time_s']}s", flush=True)

print(f"ALL DONE: {total_passed}/{total_words} pushforward words verified on N={N_CHECK} in {time.time() - t0:.2f}s")
