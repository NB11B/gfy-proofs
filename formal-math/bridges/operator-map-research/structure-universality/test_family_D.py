#!/usr/bin/env python3
"""Family D: Classical special functions (rho = 0, no sigma -> Weyl algebra Q(x)<D>).
Control test confirming that restricting the engine to rho = 0 reproduces holonomic closure."""
import json
import time
from fractions import Fraction
from math import comb, factorial
import sympy as sp

from engine_general import (
    x, ExpRat, OreOp,
    apply_word_dilation, pushforward_dilation, verify_dilation_eq,
)

RESULTS_FILE = "/workspace/research/structure-universality/results.jsonl"


def make_exp(N):
    return [Fraction(1, factorial(n)) for n in range(N)]


def make_bessel_J0(N):
    out = [Fraction(0)] * N
    for k in range((N + 1) // 2):
        if 2 * k >= N:
            break
        sign = -1 if k % 2 == 1 else 1
        out[2 * k] = Fraction(sign, (4 ** k) * (factorial(k) ** 2))
    return out


def make_airy_1(N):
    """Normalized Airy solution with y(0)=1, y'(0)=0 to (D^2 - x) y = 0."""
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(N - 3):
        out[n + 3] = out[n] / ((n + 3) * (n + 2))
    return out


def make_2F1_half(N):
    """2F1(1/2, 1/2; 1; x) = sum ((1/2)_n / n!)^2 x^n."""
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(1, N):
        out[n] = out[n - 1] * Fraction(2 * n - 1, 2 * n) ** 2
    return out


def make_legendre_half(N):
    """Even solution y(0)=1, y'(0)=0 to ((1-x^2)D^2 - 2xD + 3/4) y = 0 (nu = 1/2)."""
    out = [Fraction(0)] * N
    out[0] = Fraction(1)
    for n in range(0, N - 2, 2):
        # (n+2)(n+1) a_{n+2} = (n(n+1) - 3/4) a_n
        out[n + 2] = out[n] * (Fraction(n * (n + 1)) - Fraction(3, 4)) / ((n + 2) * (n + 1))
    return out


def make_central_binom(N):
    """(1 - 4x)^{-1/2} = sum C(2n, n) x^n."""
    return [Fraction(comb(2 * n, n)) for n in range(N)]


def make_catalan(N):
    """C(x) = sum C_n x^n."""
    return [Fraction(comb(2 * n, n), n + 1) for n in range(N)]


def run_family_D():
    t0 = time.time()
    N_GEN = 280
    N_CHECK = 220

    # Pure holonomic words (stay in Q(x)<D>) plus 2 words with S_{1/2} / Jq_{1/2} showing clean lift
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
        # Lifting into Q(x)<D, S_{1/2}>
        ["S_1/2"],
        ["Jq_1/2"],
        ["Fix:Jq_1/2"],
    ]

    seeds = [
        (
            "D1_exp",
            make_exp(N_GEN),
            OreOp({(1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1)}),
            ExpRat.zero(),
        ),
        (
            "D2_bessel_J0",
            make_bessel_J0(N_GEN),
            OreOp({(2, Fraction(1)): ExpRat.const(x), (1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(x)}),
            ExpRat.zero(),
        ),
        (
            "D3_airy_Ai1",
            make_airy_1(N_GEN),
            OreOp({(2, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-x)}),
            ExpRat.zero(),
        ),
        (
            "D4_hypergeom_2F1_half",
            make_2F1_half(N_GEN),
            OreOp({(2, Fraction(1)): ExpRat.const(x * (1 - x)), (1, Fraction(1)): ExpRat.const(1 - 2 * x), (0, Fraction(1)): ExpRat.const(sp.Rational(-1, 4))}),
            ExpRat.zero(),
        ),
        (
            "D5_legendre_nu_1_2",
            make_legendre_half(N_GEN),
            OreOp({(2, Fraction(1)): ExpRat.const(1 - x ** 2), (1, Fraction(1)): ExpRat.const(-2 * x), (0, Fraction(1)): ExpRat.const(sp.Rational(3, 4))}),
            ExpRat.zero(),
        ),
        (
            "D6a_central_binomial",
            make_central_binom(N_GEN),
            OreOp({(1, Fraction(1)): ExpRat.const(1 - 4 * x), (0, Fraction(1)): ExpRat.const(-2)}),
            ExpRat.zero(),
        ),
        (
            "D6b_catalan",
            make_catalan(N_GEN),
            OreOp({(1, Fraction(1)): ExpRat.const(x * (1 - 4 * x)), (0, Fraction(1)): ExpRat.const(1 - 2 * x)}),
            ExpRat.const(1),
        ),
    ]

    records = []
    for name, f0, L0, R0 in seeds:
        ok0, nz0, _ = verify_dilation_eq(L0, R0, f0, 260)
        assert ok0, (name, nz0)
        passed = 0
        ws = []
        for w in words:
            tw = time.time()
            Lw, Rw = pushforward_dilation(L0, R0, w)
            fw = apply_word_dilation(f0, w)
            ok, nz, mo = verify_dilation_eq(Lw, Rw, fw, N_CHECK)
            assert ok, (name, w, nz)
            # Verify rho=0 purity for holonomic words (no S_a, no exp rates)
            is_holonomic_word = not any(op.startswith("S_") or op.startswith("Jq_") or "Jq_" in op for op in w)
            scales = sorted({str(a) for (_, a) in Lw.terms})
            rates = sorted({str(r) for r in (Lw.rates() | Rw.rates()) if r != 0})
            if is_holonomic_word:
                assert scales == ["1"] and rates == [], (name, w, scales, rates)
            passed += 1
            ws.append({
                "word": w, "ok": ok, "N_checked": N_CHECK,
                "num_terms": len(Lw.terms), "order": mo,
                "scales": scales,
                "time_s": round(time.time() - tw, 3),
            })
        rec = {
            "family": "D",
            "subfamily": name,
            "classification": "FITS",
            "seed_N_checked": 260,
            "seed_ok": ok0,
            "words_passed": passed,
            "words_total": len(words),
            "words": ws,
        }
        records.append(rec)
        print(f"[Family D] {name}: seed ok (N=260), words {passed}/{len(words)} passed (N={N_CHECK})")

    with open(RESULTS_FILE, "a") as fp:
        for r in records:
            fp.write(json.dumps(r) + "\n")
    print(f"Family D done in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    run_family_D()
