#!/usr/bin/env python3
"""Tests for ore_engine_v2.py (audit fixes). Exact fractions only.

Run: PYTHONDONTWRITEBYTECODE=1 /workspace/research/operator-map-stage6/.venv6h/bin/python test_ore_engine_v2.py
Writes only test_ore_engine_v2_results.json in this folder.
"""
import sys
sys.dont_write_bytecode = True
import json
import time
from fractions import Fraction as F
from math import factorial

HERE = "/workspace/research/coefficient-patterns"
sys.path.insert(0, HERE)
sys.path.insert(0, "/workspace/research/emergence-engine")
import sympy as sp
import series_ops as so
import ore_engine as v1
import ore_engine_v2 as v2

RESULTS = {}
FAILS = []


def check(name, cond, detail=""):
    RESULTS[name] = {"pass": bool(cond), "detail": detail}
    print(("PASS " if cond else "FAIL ") + name + (f"  [{detail}]" if detail else ""), flush=True)
    if not cond:
        FAILS.append(name)


# ---------------------------------------------------------------- series evaluation
def _jq(q):
    return lambda f: so.op_Jq(f, q)

def eval_series(w, N):
    """Evaluate a word with series_ops (extended by Jq_q for any rational q). None = undefined."""
    seeds = so.make_seeds(N)
    ops = so.make_atomic_ops()
    def ev(s):
        if s in seeds:
            return seeds[s]
        if s.startswith("Fix(") and s.endswith(")"):
            inner = s[4:-1]
            d, idx = 0, -1
            for i, ch in enumerate(inner):
                if ch == "(": d += 1
                elif ch == ")": d -= 1
                elif ch == ";" and d == 0: idx = i; break
            g = ev(inner[:idx].strip())
            A = inner[idx + 1:].strip()
            if g is None:
                return None
            if A.startswith("Jq_") and "∘" not in A:
                fn = _jq(F(A[3:]))
            elif A == "Mx":
                fn = so.op_Mx
            else:
                raise NotImplementedError(A)
            return so.op_Fix(g, fn)
        lp = s.index("(")
        name = s[:lp]
        f = ev(s[lp + 1:-1])
        if f is None:
            return None
        if name.startswith("Jq_"):
            return so.op_Jq(f, F(name[3:]))
        return ops[name](f)
    return ev(w)


def residual_first_bad(word, eq, N):
    """Exact residual of eq on the series of word, first N coefficients (same prep as ore_engine)."""
    fps = eval_series(word, N + 16 + eq["r"])
    if fps is None:
        return "undefined"
    c = list(fps.coeffs)
    if fps.beta:
        ratio = F(1)
        cc = []
        for n, val in enumerate(c):
            if n:
                ratio *= (fps.beta + n) / n
            cc.append(val * ratio)
        c = cc
    if "ogf" in eq["seed"]:
        c = [c[n] / factorial(n) for n in range(len(c))]
    ds = [c[:N]]
    cur = list(c)
    for _ in range(eq["r"]):
        cur = [cur[n + 1] * (n + 1) for n in range(len(cur) - 1)]
        ds.append(cur[:N])
    res = [F(0)] * N
    cache = {}
    for t in eq["terms"]:
        rt = F(t["exp_rate"])
        if rt not in cache:
            ec = [F(1)] + [F(0)] * (N - 1)
            pw = F(1)
            fn = 1
            for n in range(1, N):
                pw *= rt
                fn *= n
                ec[n] = pw / fn
            cache[rt] = ec
        ec = cache[rt]
        co = F(int(t["coeff"]))
        k = t["x_power"]
        if t["side"] == "rhs":
            for n in range(k, N):
                res[n] += co * ec[n - k]
        else:
            sc = F(t["scale"])
            di = ds[t["deriv"]]
            for n in range(k, N):
                s_ = F(0)
                for m in range(n - k + 1):
                    s_ += di[m] * sc ** m * ec[n - k - m]
                res[n] += co * s_
    return next((n for n, v in enumerate(res) if v != 0), None)


# ---------------------------------------------------------------- fix 1: H
def test_H():
    seeds = so.make_seeds(10)
    check("fix1 series_ops.op_H(cantor_egf) is None", so.op_H(seeds["cantor_egf"]) is None)
    try:
        v2.predict_equation("H(cantor_egf)")
        check("fix1 v2 H(cantor_egf) -> undefined", False, "returned an equation")
    except v2.UndefinedSeriesError as e:
        check("fix1 v2 H(cantor_egf) -> undefined", "undefined" in str(e), str(e))
    for w in ["H(takagi_egf)", "H(cantor_ogf)", "H(takagi_ogf)"]:
        try:
            v2.predict_equation(w)
            check(f"fix1 v2 {w} -> undefined", False, "returned an equation")
        except v2.UndefinedSeriesError as e:
            check(f"fix1 v2 {w} -> undefined", True, str(e))
    # defined cases stay defined and unchanged: H at beta=0 on f(0)=0, and H at beta>0
    for w in ["H(J(cantor_egf))", "H(J12(cantor_egf))", "H(J13(takagi_ogf))", "H(Mx(takagi_egf))"]:
        a = v2.predict_equation(w)
        b = v1.predict_equation(w)
        check(f"fix1 defined {w} unchanged", a["terms"] == b["terms"])
    # H applied to an undefined series stays undefined
    try:
        v2.predict_equation("H(H(cantor_egf))")
        check("fix1 H(H(cantor_egf)) -> undefined", False)
    except v2.UndefinedSeriesError:
        check("fix1 H(H(cantor_egf)) -> undefined", True)


# ---------------------------------------------------------------- fix 2: orbit keys
def orbit_consistent(keyfn, q, scales):
    groups = {}
    for a in scales:
        groups.setdefault(a, keyfn(a, q)[0])
    # brute force: a ~ a' iff a'/a = q^k
    def same(a, b):
        r = b / a
        for k in range(-40, 41):
            if r == q ** k:
                return True
        return False
    for a in scales:
        for b in scales:
            if same(a, b) != (groups[a] == groups[b]):
                return False, (a, b)
    for a in scales:
        base, k = keyfn(a, q)
        if base * q ** k != a:
            return False, (a, "a != base*q^k")
    return True, ""


def test_orbit():
    scales = [F(n, d) for n in range(1, 13) for d in range(1, 13)]
    for q in [F(2, 3), F(3, 2), F(1, 4), F(4, 1), F(4, 9), F(9, 4), F(1, 2), F(1, 3), F(8, 27), F(3, 5)]:
        try:
            ok, why = orbit_consistent(v2._q_orbit_key, q, scales)
        except Exception as e:
            ok, why = False, repr(e)
        check(f"fix2 orbit key consistent for q={q}", ok, str(why))
    # agreement with v1 where v1 is correct (q = 1/p, p prime)
    dis = [ (a, q) for q in [F(1, 2), F(1, 3)] for a in scales if v1._q_orbit_key(a, q) != v2._q_orbit_key(a, q)]
    check("fix2 agrees with v1 for q=1/2, 1/3", not dis, str(dis[:3]))
    # v1 defect for composite p: 6 and 3/2 are in one orbit under q=1/4
    k1 = v1._q_orbit_key(F(6), F(1, 4))
    k2 = v1._q_orbit_key(F(3, 2), F(1, 4))
    n1 = v2._q_orbit_key(F(6), F(1, 4))
    n2 = v2._q_orbit_key(F(3, 2), F(1, 4))
    check("fix2 v1 split the q=1/4 orbit of 6 and 3/2", k1[0] != k2[0], f"v1 {k1} vs {k2}")
    check("fix2 v2 joins the q=1/4 orbit of 6 and 3/2", n1[0] == n2[0] and F(6) == n1[0] * F(1, 4) ** n1[1], f"v2 {n1} vs {n2}")
    k49 = v2._q_orbit_key(F(4, 9), F(1, 4))
    check("fix2 (4/9, q=1/4) key", k49 == (F(1, 9), -1) and F(1, 9) * F(1, 4) ** -1 == F(4, 9), f"{k49}; 4/9 = (1/9)*(1/4)^-1, so v1's value was right for this input")
    try:
        v1._q_orbit_key(F(4, 9), F(2, 3))
        check("fix2 v1 rejects q=2/3", False)
    except AssertionError:
        check("fix2 v1 rejects q=2/3", True)
    check("fix2 v2 (4/9, q=2/3) = (1, 2)", v2._q_orbit_key(F(4, 9), F(2, 3)) == (F(1), 2))

    # equations using q = 2/3 through the q-orbit elimination, checked on direct series
    N = 64
    for w in ["Fix(cantor_egf; Jq_2/3)", "Fix(takagi_egf; Jq_2/3)", "S_2/3(Fix(takagi_egf; Jq_2/3))",
              "Fix(cantor_ogf; Jq_2/3)", "Jq_2/3(cantor_egf)", "S_2/3(Jq_2/3(takagi_egf))",
              "Jq_2/3(S_2/3(cantor_ogf))", "Fix(takagi_ogf; Jq_2/3)", "Fix(cantor_egf; Jq_4/9)"]:
        try:
            eq = v2.predict_equation(w)
            bad = residual_first_bad(w, eq, N)
            check(f"fix2 {w} exact residual 0 on {N} coefficients", bad is None, f"first_bad={bad}, cols={eq['cols']}")
        except Exception as e:
            check(f"fix2 {w} exact residual 0 on {N} coefficients", False, repr(e))
    # negative control: perturb one coefficient, residual must become nonzero
    eq = v2.predict_equation("Fix(takagi_egf; Jq_2/3)")
    eq["terms"][0]["coeff"] = str(int(eq["terms"][0]["coeff"]) + 1)
    bad = residual_first_bad("Fix(takagi_egf; Jq_2/3)", eq, N)
    check("fix2 negative control (altered coefficient) fails", bad is not None, f"first_bad={bad}")


# ---------------------------------------------------------------- fix 3: negative rates
def test_negative_rates():
    E = sp.Symbol("E")
    x = sp.Symbol("x")
    cases = [
        ({F(-1, 2): sp.Integer(1)}, F(1, 2)),
        ({F(-1, 2): sp.Integer(1), F(0): 1 / x, F(1, 2): x ** 2}, F(1, 2)),
        ({F(-3, 4): x ** 2 + 1, F(1, 4): sp.Rational(2, 3)}, F(1, 4)),
        ({F(-2, 3): 1 / (x + 1), F(-1, 3): x, F(2, 3): sp.Integer(5)}, F(1, 3)),
        ({F(0): sp.Integer(3), F(2, 3): x}, F(1, 3)),
    ]
    for terms, br in cases:
        er = v2.ExpRat(terms)
        s = er.to_sympy(E, br)
        back = v2.ExpRat.from_sympy(s, E, br)
        same = back.terms.keys() == er.terms.keys() and all(sp.cancel(back.terms[k] - er.terms[k]) == 0 for k in er.terms)
        check(f"fix3 round-trip rates {sorted(map(str, terms))} base {br}", same, f"to_sympy={s}, back={ {str(k): str(v) for k, v in back.terms.items()} }")
    er = v1.ExpRat({F(-1, 2): sp.Integer(1)})
    b1 = v1.ExpRat.from_sympy(er.to_sympy(E, F(1, 2)), E, F(1, 2))
    check("fix3 v1 negative-rate round-trip was corrupted", F(-1, 2) not in b1.terms, str(b1.terms))
    try:
        v2.ExpRat.from_sympy(1 / (E + 1), E, F(1, 2))
        check("fix3 non-Laurent input rejected", False)
    except ValueError as e:
        check("fix3 non-Laurent input rejected", True, str(e))
    # a dilation by a negative scale produces negative rates end to end
    L = v2.OreOp({(0, F(1)): v2.ExpRat({F(1, 2): sp.Integer(1)})})
    L2 = L.left_mul_S(F(-1))
    rates = L2.rates()
    br = F(1, 2)
    ok = True
    for c in L2.terms.values():
        s = c.to_sympy(E, br)
        back = v2.ExpRat.from_sympy(s, E, br)
        ok = ok and back.terms.keys() == c.terms.keys()
    check("fix3 S_-1 produces negative rates that round-trip", F(-1, 2) in rates and ok, str(sorted(map(str, rates))))


# ---------------------------------------------------------------- fix 4: preconditions
def test_preconditions():
    for w, why in [("Fix(J12(cantor_egf); Mx)", "Fix at beta=1/2"),
                   ("Fix(J12(takagi_ogf); J)", "Fix at beta=1/2")]:
        try:
            v2.predict_equation(w)
            check(f"fix4 {w} rejected ({why})", False, "returned an equation")
        except v2.PreconditionError as e:
            check(f"fix4 {w} rejected ({why})", True, str(e))
    # strict valuation increase: S_2 preserves valuation; check _st_Fix directly
    g = v2._seed_state("cantor_egf", 20)
    r = v2._st_Fix(g, "S_2")
    check("fix4 Fix body S_2 does not strictly raise valuation -> undefined", r is None)
    check("fix4 Fix body Mx strictly raises valuation -> defined", v2._st_Fix(g, "Mx") is not None)
    # x^-1 operand valuation
    try:
        v2._require_val_ge_1(g, "test")
        check("fix4 x^-1 operand of valuation 0 rejected", False)
    except v2.PreconditionError as e:
        check("fix4 x^-1 operand of valuation 0 rejected", True, str(e))
    try:
        v2._require_val_ge_1(v2._st_Mx(g), "test")
        check("fix4 x^-1 operand of valuation 1 accepted", True)
    except v2.PreconditionError:
        check("fix4 x^-1 operand of valuation 1 accepted", False)
    # undefined D at beta > 0 (series_ops.op_D returns None)
    try:
        v2.predict_equation("D(J12(cantor_egf))")
        check("fix4 D at beta=1/2 rejected as undefined", False, "returned an equation")
    except v2.UndefinedSeriesError as e:
        check("fix4 D at beta=1/2 rejected as undefined", True, str(e))


# ---------------------------------------------------------------- fix 5: Q(R) = 0 flag
def test_homog_flag():
    # Synthetic: R = 1 + e^{x/2} is annihilated by Q = (D - 1/2) D (audit counterexample).
    R = v2.ExpRat({F(0): sp.Integer(1), F(1, 2): sp.Integer(1)})
    # L = Takagi seed operator 1 - (1+e^{x/2})/4 S_{1/2}: its D-elimination multiplier is Q = (D - 1/2) D,
    # and (D - 1/2) D (1 + e^{x/2}) = 0.
    L, _, _, _ = v2.seed_eq("takagi_egf")
    v2._HOMOG_EVENTS.clear()
    Lt, QR = v2.elim_right_D(L, R)
    ev1 = list(v2._HOMOG_EVENTS)
    check("fix5 elim_right_D flags Q(R)=0 for R=1+e^{x/2}", QR.is_zero() and len(ev1) == 1, f"events={ev1}")
    # Takagi seed RHS is not annihilated by that elimination
    L0, R0, _, _ = v2.seed_eq("takagi_egf")
    v2._HOMOG_EVENTS.clear()
    Lt, QR = v2.elim_right_D(L0, R0)
    check("fix5 Takagi seed under elim_right_D not flagged", (not QR.is_zero()) and not v2._HOMOG_EVENTS)
    a = v2.predict_equation("D(takagi_egf)")
    check("fix5 output carries homogenization_warning=False for D(takagi_egf)", a.get("homogenization_warning") is False, str(a.get("homogenization_events")))
    b = v2.predict_equation("J2(J2(cantor_ogf))")
    check("fix5 output carries homogenization_warning=False for Cantor word", b.get("homogenization_warning") is False)


# ---------------------------------------------------------------- regression
KEYS = ["word", "seed", "prep", "r", "scales", "cols", "terms"]

def regression():
    sets = {}
    sets["corpus_78"] = [json.loads(l)["word"] for l in open(f"{HERE}/corpus.jsonl") if l.strip()]
    sets["heldout_100"] = [json.loads(l)["word"] for l in open(f"{HERE}/heldout_100_results.jsonl") if l.strip()]
    closed = [json.loads(l) for l in open(f"{HERE}/open_129_closed_equations.jsonl") if l.strip()]
    sets["open_closed_123"] = [e["word"] for e in closed]
    stored = {e["word"]: e for e in closed}
    out = {}
    changed = []
    for name, words in sets.items():
        ident = 0
        errs = []
        warn = []
        t0 = time.monotonic()
        stored_same = 0
        for w in words:
            try:
                a = v1.predict_equation(w)
                b = v2.predict_equation(w)
            except Exception as e:
                errs.append((w, repr(e)))
                continue
            if all(a[k] == b[k] for k in KEYS):
                ident += 1
            else:
                changed.append((name, w))
            if b.get("homogenization_warning"):
                warn.append(w)
            if name == "open_closed_123":
                s_ = stored[w]
                if all(s_[k] == b[k] for k in KEYS):
                    stored_same += 1
        out[name] = {"words": len(words), "identical_v1_v2": ident, "errors": errs,
                     "homogenization_warnings": warn, "seconds": round(time.monotonic() - t0, 1)}
        if name == "open_closed_123":
            out[name]["identical_to_stored_v1_equations"] = stored_same
        print(f"regression {name}: {json.dumps(out[name])}", flush=True)
    out["changed"] = changed
    RESULTS["regression"] = out
    check("regression all outputs identical v1 vs v2", not changed and all(not v["errors"] for k, v in out.items() if k != "changed"),
          f"changed={len(changed)}")


if __name__ == "__main__":
    test_H()
    test_orbit()
    test_negative_rates()
    test_preconditions()
    test_homog_flag()
    if "--no-regression" not in sys.argv:
        regression()
    RESULTS["failures"] = FAILS
    json.dump(RESULTS, open(f"{HERE}/test_ore_engine_v2_results.json", "w"), indent=1, default=str)
    print(f"TOTAL failures: {len(FAILS)} {FAILS}")
    sys.exit(1 if FAILS else 0)
