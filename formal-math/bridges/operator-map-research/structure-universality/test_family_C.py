#!/usr/bin/env python3
"""Family C: Mahler functions (Thue-Morse, Lacunary sum x^{2^n}, Stern diatomic,
Baum-Sweet, Rudin-Shapiro) with NON-CONSTANT twist D * sigma_2 = 2x * sigma_2 * D."""
import json
import time
from fractions import Fraction
import sympy as sp

from engine_general import (
    x, MahlerOreOp, step_mahler, apply_word_mahler, verify_mahler_eq,
)

RESULTS_FILE = "/workspace/research/structure-universality/results.jsonl"


def make_thue_morse(N):
    return [Fraction(-1 if bin(n).count("1") % 2 == 1 else 1) for n in range(N)]


def make_lacunary(N):
    a = [Fraction(0)] * N
    p = 1
    while p < N:
        a[p] = Fraction(1)
        p *= 2
    return a


def make_stern(N):
    # s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1); series sum_{n>=0} s(n+1) x^n
    s = [0] * (N + 2)
    s[1] = 1
    for n in range(2, N + 2):
        if n % 2 == 0:
            s[n] = s[n // 2]
        else:
            s[n] = s[n // 2] + s[n // 2 + 1]
    return [Fraction(s[n + 1]) for n in range(N)]


def make_baum_sweet(N):
    # b_0 = 1; for n >= 1, b_n = 1 iff binary rep of n has no odd-length block of 0s
    b = [Fraction(0)] * N
    b[0] = Fraction(1)
    for n in range(1, N):
        bits = bin(n)[2:]
        ok = all(len(blk) % 2 == 0 for blk in bits.split("1"))
        b[n] = Fraction(1 if ok else 0)
    return b


def make_rudin_shapiro(N):
    r = [0] * N
    r[0] = 1
    for n in range(1, N):
        if n % 2 == 0:
            r[n] = r[n // 2]
        elif n % 4 == 1:
            r[n] = r[n // 4]
        else:
            r[n] = -r[n // 2]
    return [Fraction(v) for v in r]


def run_family_C():
    t0 = time.time()
    N_GEN = 280
    N_CHECK = 220

    words = [
        ["D"],
        ["J"],
        ["J2"],
        ["Mx"],
        ["Mx", "H"],
        ["sigma"],
        ["D", "sigma"],
        ["sigma", "D"],
        ["Fix:Mx"],
        ["Fix:J"],
        ["Fix:J2"],
        ["Fix:Mx∘sigma"],
        ["Fix:J∘sigma"],
        ["D", "Fix:J"],
        ["J", "Fix:Mx∘sigma"],
    ]

    seeds = [
        (
            "C1_thue_morse",
            make_thue_morse(N_GEN),
            MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -(1 - x)}),
            sp.Integer(0),
        ),
        (
            "C2_lacunary_sum_x_2n",
            make_lacunary(N_GEN),
            MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): sp.Integer(-1)}),
            x,
        ),
        (
            "C3_stern_diatomic",
            make_stern(N_GEN),
            MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -(1 + x + x ** 2)}),
            sp.Integer(0),
        ),
        (
            "C4_baum_sweet",
            make_baum_sweet(N_GEN),
            MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -x, (0, 2): sp.Integer(-1)}),
            sp.Integer(0),
        ),
        (
            "C5_rudin_shapiro",
            make_rudin_shapiro(N_GEN),
            MahlerOreOp(2, {(0, 0): sp.Integer(1), (0, 1): -(1 - x), (0, 2): -2 * x}),
            sp.Integer(0),
        ),
    ]

    records = []
    for name, f0, L0, R0 in seeds:
        ok0, nz0, _ = verify_mahler_eq(L0, R0, f0, 260)
        assert ok0, (name, nz0)
        passed = 0
        ws = []
        for w in words:
            tw = time.time()
            L, R = L0, R0
            for op in w:
                L, R = step_mahler(L, R, op)
            fw = apply_word_mahler(f0, w, 2)
            ok, nz, mo = verify_mahler_eq(L, R, fw, N_CHECK)
            assert ok, (name, w, nz)
            passed += 1
            ws.append({
                "word": w, "ok": ok, "N_checked": N_CHECK,
                "num_terms": len(L.terms), "order": mo,
                "time_s": round(time.time() - tw, 3),
            })
        rec = {
            "family": "C",
            "subfamily": name,
            "classification": "FITS-GENERALIZED",
            "extension_needed": "Mahler substitution sigma_k: x->x^k with non-constant twist D*sigma_k = k*x^{k-1}*sigma_k*D (equivalently constant twist theta*sigma_k = k*sigma_k*theta for Euler operator theta=xD); does NOT commute with dilations S_a (Baumslag-Solitar relation S_a*sigma_k = sigma_k*S_{a^k}).",
            "seed_N_checked": 260,
            "seed_ok": ok0,
            "words_passed": passed,
            "words_total": len(words),
            "words": ws,
        }
        records.append(rec)
        print(f"[Family C] {name}: seed ok (N=260), words {passed}/{len(words)} passed (N={N_CHECK})")

    with open(RESULTS_FILE, "a") as fp:
        for r in records:
            fp.write(json.dumps(r) + "\n")
    print(f"Family C done in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    run_family_C()
