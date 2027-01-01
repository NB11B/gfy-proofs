#!/usr/bin/env python3
"""Family B: q-series (bivariate partition/q-Pochhammer, partial Jacobi theta,
Rogers-Ramanujan G and H, q-exponentials e_q and E_q).
Tests pushforward under both q-operators (Dq, Jq, S_q, Mx, Fix:Jq) and ordinary (D, J, J2, H, Fix:Mx, Fix:J)."""
import json
import time
from fractions import Fraction
import sympy as sp

from engine_general import (
    x, ExpRat, OreOp, frac_to_sp,
    apply_word_dilation, pushforward_dilation, verify_dilation_eq,
)

RESULTS_FILE = "/workspace/research/structure-universality/results.jsonl"


def make_bivar_partition(N, q=Fraction(1, 2)):
    """P(x; q) = (qx; q)_inf^{-1} = sum q^n x^n / (q; q)_n."""
    a = [Fraction(0)] * N
    a[0] = Fraction(1)
    qpow = q
    for n in range(1, N):
        a[n] = a[n - 1] * q / (Fraction(1) - qpow)
        qpow *= q
    return a


def make_partial_theta(N, q=Fraction(1, 2)):
    """theta_+(x; q) = sum_{n>=0} q^{n(n-1)/2} x^n."""
    a = [Fraction(0)] * N
    a[0] = Fraction(1)
    qpow = Fraction(1)
    for n in range(1, N):
        a[n] = a[n - 1] * qpow
        qpow *= q
    return a


def make_rogers_ramanujan_G(N, q=Fraction(1, 2)):
    """G(x; q) = sum_{n>=0} q^{n^2} x^n / (q; q)_n."""
    a = [Fraction(0)] * N
    a[0] = Fraction(1)
    qpow = q
    for n in range(1, N):
        a[n] = a[n - 1] * (q ** (2 * n - 1)) / (Fraction(1) - qpow)
        qpow *= q
    return a


def make_rogers_ramanujan_H(N, q=Fraction(1, 2)):
    """H(x; q) = sum_{n>=0} q^{n(n+1)} x^n / (q; q)_n."""
    a = [Fraction(0)] * N
    a[0] = Fraction(1)
    qpow = q
    for n in range(1, N):
        a[n] = a[n - 1] * (q ** (2 * n)) / (Fraction(1) - qpow)
        qpow *= q
    return a


def make_eq(N, q=Fraction(1, 2)):
    """e_q(x) = sum_{n>=0} x^n / (q; q)_n."""
    a = [Fraction(0)] * N
    a[0] = Fraction(1)
    qpow = q
    for n in range(1, N):
        a[n] = a[n - 1] / (Fraction(1) - qpow)
        qpow *= q
    return a


def make_Eq(N, q=Fraction(1, 2)):
    """E_q(x) = sum_{n>=0} q^{n(n-1)/2} x^n / (q; q)_n."""
    a = [Fraction(0)] * N
    a[0] = Fraction(1)
    qpow = q
    for n in range(1, N):
        a[n] = a[n - 1] * (q ** (n - 1)) / (Fraction(1) - qpow)
        qpow *= q
    return a


def run_family_B():
    t0 = time.time()
    q = Fraction(1, 2)
    sq = frac_to_sp(q)
    N_GEN = 280
    N_CHECK = 220

    words = [
        # Pure q-operators
        ["Dq_1/2"],
        ["Jq_1/2"],
        ["S_1/2"],
        ["Mx"],
        ["Fix:Jq_1/2"],
        ["Dq_1/2", "Dq_1/2"],
        ["Jq_1/2", "Mx"],
        # Ordinary differential / integral operators (mixes in D with twist D*S_q = q*S_q*D)
        ["D"],
        ["J"],
        ["J2"],
        ["Mx", "H"],
        ["Fix:Mx"],
        ["Fix:J"],
        # Mixed q and ordinary D
        ["D", "Dq_1/2"],
        ["Dq_1/2", "D"],
        ["D", "Fix:Jq_1/2"],
    ]

    seeds = [
        (
            "B1_bivariate_partition_P_x_q",
            make_bivar_partition(N_GEN, q),
            OreOp({(0, Fraction(1)): ExpRat.const(1 - sq * x), (0, q): ExpRat.const(-1)}),
            ExpRat.zero(),
            "FITS",
        ),
        (
            "B2_partial_jacobi_theta",
            make_partial_theta(N_GEN, q),
            OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-x)}),
            ExpRat.const(1),
            "FITS",
        ),
        (
            "B3a_rogers_ramanujan_G",
            make_rogers_ramanujan_G(N_GEN, q),
            OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-1), (0, q * q): ExpRat.const(-sq * x)}),
            ExpRat.zero(),
            "FITS",
        ),
        (
            "B3b_rogers_ramanujan_H",
            make_rogers_ramanujan_H(N_GEN, q),
            OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-1), (0, q * q): ExpRat.const(-(sq ** 2) * x)}),
            ExpRat.zero(),
            "FITS",
        ),
        (
            "B4a_q_exp_little_eq",
            make_eq(N_GEN, q),
            OreOp({(0, Fraction(1)): ExpRat.const(1 - x), (0, q): ExpRat.const(-1)}),
            ExpRat.zero(),
            "FITS",
        ),
        (
            "B4b_q_exp_big_Eq",
            make_Eq(N_GEN, q),
            OreOp({(0, Fraction(1)): ExpRat.const(1), (0, q): ExpRat.const(-(1 + x))}),
            ExpRat.zero(),
            "FITS",
        ),
    ]

    records = []
    for name, f0, L0, R0, cls in seeds:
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
            passed += 1
            ws.append({
                "word": w, "ok": ok, "N_checked": N_CHECK,
                "num_terms": len(Lw.terms), "order": mo,
                "time_s": round(time.time() - tw, 3),
            })
        rec = {
            "family": "B",
            "subfamily": name,
            "classification": cls,
            "seed_N_checked": 260,
            "seed_ok": ok0,
            "words_passed": passed,
            "words_total": len(words),
            "words": ws,
        }
        records.append(rec)
        print(f"[Family B] {name}: seed ok (N=260), words {passed}/{len(words)} passed (N={N_CHECK})")

    # Note univariate P(q) = (q; q)_inf^{-1} as a negative contrast
    records.append({
        "family": "B",
        "subfamily": "B1_contrast_univariate_partition_Pq",
        "classification": "DOES-NOT-FIT",
        "reason": "Specialization x=1 as a function of q alone, P(q)=prod(1-q^n)^{-1}=q^{1/24}/eta(tau), is a modular form of weight -1/2; satisfies no finite-order linear ODE or q-difference equation over C(q) (literature: Mahler 1969, Nesterenko 1996).",
    })

    with open(RESULTS_FILE, "a") as fp:
        for r in records:
            fp.write(json.dumps(r) + "\n")
    print(f"Family B done in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    run_family_B()
