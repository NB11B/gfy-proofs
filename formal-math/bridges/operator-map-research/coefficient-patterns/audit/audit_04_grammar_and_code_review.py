#!/usr/bin/env python3
"""Audit 7 & 8: Benchmark grammar coverage, Stage 11 Lean comparison, and ore_engine.py code review."""
import json
import sys
from fractions import Fraction
from math import factorial
import sympy as sp

sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/coefficient-patterns")
import series_ops as so
import ore_engine as oe

print("=== 7. COMPLETE 943-WORD BENCHMARK GRAMMAR AUDIT ===")
conf = json.load(open("/workspace/research/coefficient-patterns/confirmed_814.json"))
opn = json.load(open("/workspace/research/coefficient-patterns/open_129.json"))
all_words = conf + opn
print(f"Total benchmark words: {len(all_words)} (confirmed={len(conf)}, open={len(opn)})")

all_ops = set()
beta_gt0_ops = set()
fix_bodies = set()
seeds_seen = set()
unsupported = []

for rec in all_words:
    w = rec["word"]
    seed, ops = oe.parse_word(w)
    seeds_seen.add(seed)
    beta = Fraction(0)
    for op in ops:
        all_ops.add(op)
        if op.startswith("Fix:"):
            fix_bodies.add(op[4:])
        if beta != 0:
            beta_gt0_ops.add((op, str(beta)))
        if op in ("J12", "J13") or (beta != 0 and op in ("J", "J2")):
            alpha = {"J12": Fraction(1, 2), "J13": Fraction(1, 3), "J": Fraction(1), "J2": Fraction(2)}[op]
            nb = beta + alpha
            beta = nb - int(nb)

print(f"Seeds: {sorted(seeds_seen)}")
print(f"Distinct atomic/Fix ops ({len(all_ops)}): {sorted(all_ops)}")
print(f"Distinct Fix bodies ({len(fix_bodies)}): {sorted(fix_bodies)}")
print(f"Ops applied when beta > 0 ({len(beta_gt0_ops)}): {sorted(beta_gt0_ops)}")

# Check the 6 still-open words from open_129_summary.json:
summary = json.load(open("/workspace/research/coefficient-patterns/open_129_summary.json"))
print("open_129_summary keys:", list(summary.keys()))
still_open = summary.get("still_open_6", summary.get("still_open", []))
print("Still open 6 words:", still_open)

print("\n=== 8. ADVERSARIAL CODE REVIEW OF ore_engine.py ===")

# Helper to verify an ore_engine prediction against series_ops on N=40 terms
def verify_word_exact(w: str, N_test: int = 40):
    seeds = so.make_seeds(N_test + 16)
    ops_map = so.make_atomic_ops()
    # Evaluate word using series_ops
    def eval_w(s):
        if s in seeds:
            return seeds[s]
        if s.startswith("Fix(") and s.endswith(")"):
            inner = s[4:-1]
            d, idx = 0, -1
            for i, ch in enumerate(inner):
                if ch == "(": d += 1
                elif ch == ")": d -= 1
                elif ch == ";" and d == 0: idx = i; break
            g = eval_w(inner[:idx].strip())
            A_name = inner[idx+1:].strip()
            if A_name == "Mx":
                return so.op_Fix(g, ops_map["Mx"])
            raise NotImplementedError(A_name)
        lp = s.index("(")
        return ops_map[s[:lp]](eval_w(s[lp+1:-1]))

    fps = eval_w(w)
    if fps is None:
        return "UNDEFINED_IN_SERIES_OPS"
    pe = oe.predict_equation(w)
    c = list(fps.coeffs)
    if fps.beta:
        ratio = Fraction(1)
        cc = []
        for k_i, val in enumerate(c):
            if k_i: ratio *= (fps.beta + k_i) / k_i
            cc.append(val * ratio)
        c = cc
    if "ogf" in pe["seed"]:
        c = [c[k_i] / factorial(k_i) for k_i in range(len(c))]
    ds = [c[:N_test]]
    cur = list(c)
    for _ in range(pe["r"]):
        cur = [cur[k_i + 1] * (k_i + 1) for k_i in range(len(cur) - 1)]
        ds.append(cur[:N_test])
    res = [Fraction(0)] * N_test
    exp_cache = {}
    for t in pe["terms"]:
        rt = Fraction(t["exp_rate"])
        if rt not in exp_cache:
            ec = [Fraction(1)] + [Fraction(0)] * (N_test - 1)
            if rt != 0:
                pw = Fraction(1)
                fn = 1
                for k_i in range(1, N_test):
                    pw *= rt
                    fn *= k_i
                    ec[k_i] = pw / fn
            exp_cache[rt] = ec
        ec = exp_cache[rt]
        co = Fraction(int(t["coeff"]))
        k_p = t["x_power"]
        if t["side"] == "rhs":
            for k_i in range(k_p, N_test):
                res[k_i] += co * ec[k_i - k_p]
        else:
            sc = Fraction(t["scale"])
            di = ds[t["deriv"]]
            dil = [di[m] * (sc ** m) for m in range(N_test - k_p)]
            for k_i in range(k_p, N_test):
                s_val = Fraction(0)
                for m in range(k_i - k_p + 1):
                    if dil[m] and ec[k_i - k_p - m]:
                        s_val += dil[m] * ec[k_i - k_p - m]
                res[k_i] += co * s_val
    bad = next((i for i, v in enumerate(res) if v != 0), None)
    return "PASS" if bad is None else f"FAIL_AT_{bad}"

# 8.1 Test Mx with beta > 0 (elim_right_xD_plus_beta branch!) on all 4 seeds:
for w in ["Mx(J12(cantor_egf))", "Mx(J12(cantor_ogf))", "Mx(J12(takagi_egf))", "Mx(J12(takagi_ogf))", "H(J12(cantor_egf))", "H(J12(takagi_ogf))"]:
    st = verify_word_exact(w, 30)
    print(f"Test {w}: {st}")

# 8.2 Test H on beta=0 when f(0) != 0 (e.g. H(cantor_egf)):
# series_ops.op_H returns None, yet ore_engine silently emits an equation!
fps_h = so.op_H(so.make_seeds(10)["cantor_egf"])
pe_h = oe.predict_equation("H(cantor_egf)")
print(f"Edge case H(cantor_egf): series_ops={fps_h}, ore_engine silently returns eq with r={pe_h['r']}, cols={pe_h['cols']} (NO f(0)=0 guard!)")

# 8.3 Test _q_orbit_key with non-prime-reciprocal q (e.g. q = 2/3 or q = 1/4):
for bad_q in [Fraction(2, 3), Fraction(1, 4)]:
    try:
        res_qk = oe._q_orbit_key(Fraction(4, 9), bad_q)
        print(f"Edge case _q_orbit_key(4/9, {bad_q}) returned {res_qk} (check correctness!)")
    except AssertionError as ex:
        print(f"Edge case _q_orbit_key(4/9, {bad_q}) raised AssertionError (assumes q = 1/p!)")

# 8.4 Test _q_orbit_key(Fraction(1, 2), Fraction(1, 4)) — wait: 4 is composite!
# Look at _q_orbit_key: num % 4 == 0, den % 4 == 0! If a = 1/2 and q = 1/4, den=2 is not divisible by 4,
# whereas if a = 1/8 and q = 1/4, den=8 -> 2, k=1, base=1/2 (1/8 = (1/2)*(1/4)^1, which actually works for 1/4!).
# Wait: what about q = 2/3? AssertionError!

# 8.5 Test ExpRat.to_sympy with negative rate:
try:
    er_neg = oe.ExpRat({Fraction(-1, 2): sp.Integer(1)})
    sym_neg = er_neg.to_sympy(sp.Symbol("E"), Fraction(1, 2))
    er_back = oe.ExpRat.from_sympy(sym_neg, sp.Symbol("E"), Fraction(1, 2))
    print(f"Edge case negative rate: to_sympy={sym_neg}, from_sympy={er_back.terms} (BUG if E in den!)")
except Exception as ex:
    print(f"Edge case negative rate raised {type(ex).__name__}: {ex}")

# 8.6 Check whether ANY Takagi word in corpus.jsonl or open_129_closed_equations.jsonl became homogeneous (R=0):
corp = [json.loads(l) for l in open("/workspace/research/coefficient-patterns/corpus.jsonl") if l.strip()]
closed123 = [json.loads(l) for l in open("/workspace/research/coefficient-patterns/open_129_closed_equations.jsonl") if l.strip()]
tak_homog_corp = [e["word"] for e in corp if "takagi" in e["word"] and not any(t["side"] == "rhs" for t in e.get("nonzero_terms", e.get("terms", [])))]
tak_homog_123 = [e["word"] for e in closed123 if "takagi" in e["word"] and not any(t["side"] == "rhs" for t in e.get("terms", []))]
print(f"Takagi words with R=0 (homogeneous): corpus={len(tak_homog_corp)}, open_129_closed={len(tak_homog_123)}")
