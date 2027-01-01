#!/usr/bin/env python3
"""Family A: Other self-similar seeds (Unequal Cantor, 2-map incommensurate IFS,
Weierstrass power-series analog, de Rham / Lebesgue singular function, Minkowski ?(x))."""
import json
import time
from fractions import Fraction
from math import comb, factorial
import sympy as sp

from engine_general import (
    x, ExpRat, OreOp, frac_to_sp,
    apply_word_dilation, pushforward_dilation, verify_dilation_eq,
)

RESULTS_FILE = "/workspace/research/structure-universality/results.jsonl"


def egf_from_moments(m):
    return [m[n] / factorial(n) for n in range(len(m))]


def make_unequal_cantor_egf(N, p=Fraction(1, 3)):
    """mu = p S_{1/3,0} mu + (1-p) S_{1/3,2/3} mu."""
    q = Fraction(1) - p
    m = [Fraction(0)] * N
    m[0] = Fraction(1)
    for n in range(1, N):
        # m_n = p (1/3)^n m_n + q sum_{k=0}^n C(n,k) (1/3)^k (2/3)^{n-k} m_k
        # (1 - (1/3)^n) m_n = q sum_{k=0}^{n-1} C(n,k) (1/3)^k (2/3)^{n-k} m_k
        s = Fraction(0)
        p3 = Fraction(1, 3) ** n
        pow2 = Fraction(1)
        for k in range(n - 1, -1, -1):
            pow2 *= 2
            s += comb(n, k) * pow2 * m[k]
        m[n] = q * s * p3 / (Fraction(1) - p3)
    return egf_from_moments(m)


def make_incommensurate_ifs_egf(N):
    """mu = (1/2) S_{1/2,0} mu + (1/2) S_{1/3,2/3} mu."""
    m = [Fraction(0)] * N
    m[0] = Fraction(1)
    for n in range(1, N):
        # m_n = (1/2)(1/2)^n m_n + (1/2) sum_{k=0}^n C(n,k) (1/3)^k (2/3)^{n-k} m_k
        lhs = Fraction(1) - Fraction(1, 2) ** (n + 1) - Fraction(1, 2) * (Fraction(1, 3) ** n)
        s = Fraction(0)
        p3 = Fraction(1, 3) ** n
        pow2 = Fraction(1)
        for k in range(n - 1, -1, -1):
            pow2 *= 2
            s += comb(n, k) * pow2 * m[k]
        m[n] = Fraction(1, 2) * s * p3 / lhs
    return egf_from_moments(m)


def make_weierstrass_ps(N):
    """W_ps(x) = sum_{n>=0} 2^{-n} cos(2^{-n} x)."""
    out = [Fraction(0)] * N
    for k in range((N + 1) // 2):
        deg = 2 * k
        if deg >= N:
            break
        p2 = 2 ** (2 * k + 1)
        sign = -1 if k % 2 == 1 else 1
        out[deg] = Fraction(sign * p2, factorial(deg) * (p2 - 1))
    return out


def make_derham_egf(N, p=Fraction(1, 3)):
    """dL_p = p S_{1/2,0} dL_p + (1-p) S_{1/2,1/2} dL_p."""
    q = Fraction(1) - p
    m = [Fraction(0)] * N
    m[0] = Fraction(1)
    for n in range(1, N):
        p2 = Fraction(1, 2) ** n
        s = Fraction(0)
        for k in range(n):
            s += comb(n, k) * m[k]
        m[n] = q * s * p2 / (Fraction(1) - p2)
    return egf_from_moments(m)


def test_minkowski():
    """Exact symbolic proof + exact Stern-Brocot dyadic check for Minkowski ?(x) Stieltjes transform."""
    z, u = sp.symbols("z u")
    # Check integrand identities:
    # t1 = u/(1+u) => 1/(1 + z*t1) = (1+u)/(1 + (1+z)*u)
    id1 = sp.simplify(1 / (1 + z * u / (1 + u)) - (1 / (1 + z) + (z / (1 + z)) / (1 + (1 + z) * u)))
    # t2 = 1/(1+u) => 1/(1 + z*t2) = (1+u)/(1 + z + u) = 1 - (z/(1+z)) / (1 + u/(1+z))
    id2 = sp.simplify(1 / (1 + z / (1 + u)) - (1 - (z / (1 + z)) / (1 + u / (1 + z))))
    assert id1 == 0 and id2 == 0, (id1, id2)
    # Non-commutation of sigma1(z) = z+1 and sigma2(z) = 1/(z+1):
    s1s2 = sp.cancel(1 / (z + 1) + 1)
    s2s1 = sp.cancel(1 / ((z + 1) + 1))
    assert sp.simplify(s1s2 - s2s1) != 0
    # Verify on exact Stern-Brocot measure at depth k (2^k points of weight 2^{-k}):
    # Level 0: single mass at u = 1/2? Better: recursively build S_k from S_{k-1}:
    # S_0 = [Fraction(1, 2)] (or [0, 1] endpoints; using midpoints of Farey intervals or the exact
    # invariant pushforward: if mu_k = 1/2 T1_* mu_{k-1} + 1/2 T2_* mu_{k-1}, then G_k(z) satisfies
    # G_k(z) = 1/2(1 + 1/(1+z)) + z/(2(1+z)) * (G_{k-1}(z+1) - G_{k-1}(1/(z+1))) EXACTLY for all k>=1!)
    pts = [Fraction(1, 2)]
    def G_of(plist, zval):
        return sum(Fraction(1, 1) / (Fraction(1) + zval * t) for t in plist) / len(plist)
    for k in range(1, 8):
        prev = pts
        pts = [t / (1 + t) for t in prev] + [Fraction(1) / (1 + t) for t in prev]
        for zval in [Fraction(1, 1), Fraction(2, 1), Fraction(1, 3), Fraction(5, 2)]:
            lhs = G_of(pts, zval)
            rhs = (Fraction(1, 2) * (1 + Fraction(1) / (1 + zval))
                   + zval / (2 * (1 + zval)) * (G_of(prev, zval + 1) - G_of(prev, Fraction(1) / (1 + zval))))
            assert lhs == rhs, (k, zval, lhs, rhs)
    return {
        "family": "A",
        "subfamily": "A5_minkowski_question_mark",
        "classification": "DOES-NOT-FIT",
        "seed_verified": True,
        "mobius_identities_proved": True,
        "non_commuting_example": {"s1_s2": str(s1s2), "s2_s1": str(s2s1)},
        "dyadic_pushforward_verified_depth": 7,
        "reason": "Self-similarity uses non-commuting Mobius maps z->z+1 and z->1/(z+1) (free semigroup in PGL_2(Z)), parabolic fixed point at 0 (derivative 1), no affine dilation S_a and no Mellin pole comb.",
    }


def run_family_A():
    t0 = time.time()
    N_GEN = 212
    N_CHECK = 200

    # Define 12 diverse operator words (including D, J, Mx, H, S_a, J_q, Fix)
    words_std = [
        ["D"],
        ["J"],
        ["J2"],
        ["Mx"],
        ["Mx", "H"],
        ["S_1/2"],
        ["Jq_1/2"],
        ["Fix:Mx"],
        ["Fix:J"],
        ["Fix:J2"],
        ["Fix:Jq_1/2"],
        ["D", "Fix:J"],
        ["J", "Fix:Mx"],
        ["Mx", "Fix:J"],
        ["Fix:Mx∘S_1/2"],
    ]

    seeds = [
        (
            "A1_unequal_cantor_p1_3",
            make_unequal_cantor_egf(N_GEN, Fraction(1, 3)),
            OreOp({
                (0, Fraction(1)): ExpRat.const(1),
                (0, Fraction(1, 3)): ExpRat({Fraction(0): sp.Rational(-1, 3), Fraction(2, 3): sp.Rational(-2, 3)}),
            }),
            ExpRat.zero(),
            "FITS",
        ),
        (
            "A2_incommensurate_IFS_1_2_and_1_3",
            make_incommensurate_ifs_egf(N_GEN),
            OreOp({
                (0, Fraction(1)): ExpRat.const(1),
                (0, Fraction(1, 2)): ExpRat.const(sp.Rational(-1, 2)),
                (0, Fraction(1, 3)): ExpRat({Fraction(2, 3): sp.Rational(-1, 2)}),
            }),
            ExpRat.zero(),
            "FITS-GENERALIZED",
        ),
        (
            "A3_weierstrass_ps_analog",
            make_weierstrass_ps(N_GEN),
            OreOp({
                (2, Fraction(1)): ExpRat.const(1),
                (0, Fraction(1)): ExpRat.const(1),
                (2, Fraction(1, 2)): ExpRat.const(sp.Rational(-1, 8)),
                (0, Fraction(1, 2)): ExpRat.const(sp.Rational(-1, 2)),
            }),
            ExpRat.zero(),
            "FITS",
        ),
        (
            "A4_derham_lebesgue_p1_3",
            make_derham_egf(N_GEN, Fraction(1, 3)),
            OreOp({
                (0, Fraction(1)): ExpRat.const(1),
                (0, Fraction(1, 2)): ExpRat({Fraction(0): sp.Rational(-1, 3), Fraction(1, 2): sp.Rational(-2, 3)}),
            }),
            ExpRat.zero(),
            "FITS",
        ),
    ]

    records = []
    for name, f0, L0, R0, cls in seeds:
        ok0, nz0, mo0 = verify_dilation_eq(L0, R0, f0, 205)
        assert ok0, (name, nz0)
        passed = 0
        word_summaries = []
        for w in words_std:
            tw = time.time()
            Lw, Rw = pushforward_dilation(L0, R0, w)
            fw = apply_word_dilation(f0, w)
            # Check on N_CHECK (220) coefficients
            ok, nz, mo = verify_dilation_eq(Lw, Rw, fw, N_CHECK)
            assert ok, (name, w, nz)
            passed += 1
            word_summaries.append({
                "word": w,
                "ok": ok,
                "N_checked": N_CHECK,
                "num_terms": len(Lw.terms),
                "order": mo,
                "time_s": round(time.time() - tw, 3),
            })
        rec = {
            "family": "A",
            "subfamily": name,
            "classification": cls,
            "seed_N_checked": 205,
            "seed_ok": ok0,
            "words_passed": passed,
            "words_total": len(words_std),
            "words": word_summaries,
        }
        records.append(rec)
        print(f"[Family A] {name}: seed ok (N=205), words {passed}/{len(words_std)} passed (N={N_CHECK})")

    mink = test_minkowski()
    records.append(mink)
    print(f"[Family A] {mink['subfamily']}: {mink['classification']} (Mobius identities proved, depth-7 dyadic verified)")

    with open(RESULTS_FILE, "a") as fp:
        for r in records:
            fp.write(json.dumps(r) + "\n")
    print(f"Family A done in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    run_family_A()
