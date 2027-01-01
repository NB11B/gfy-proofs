#!/usr/bin/env python3
"""Families E (Number theory via Mellin/Dirichlet) and F (Modular forms under PSL_2(Z))."""
import json
import time
from fractions import Fraction
from math import factorial
import sympy as sp

from engine_general import (
    x, ExpRat, OreOp, ps_mul, ps_D,
    apply_word_dilation, pushforward_dilation, verify_dilation_eq,
)

RESULTS_FILE = "/workspace/research/structure-universality/results.jsonl"


def make_smooth_egf(N, primes):
    """g_B(x) = sum_{n B-smooth} n^{-2} e^{x/n} = sum_{k>=0} (zeta_B(k+2) / k!) x^k."""
    out = []
    for k in range(N):
        val = Fraction(1, factorial(k))
        for p in primes:
            pk = p ** (k + 2)
            val *= Fraction(pk, pk - 1)
        out.append(val)
    return out


def make_euler_op(primes):
    """(D - 1) * prod_{p in primes} (1 - p^{-2} S_{1/p})."""
    L = OreOp({(0, Fraction(1)): ExpRat.const(1)})
    for p in primes:
        fac = OreOp({(0, Fraction(1)): ExpRat.const(1), (0, Fraction(1, p)): ExpRat.const(sp.Rational(-1, p * p))})
        L = L.compose(fac)
    Dm1 = OreOp({(1, Fraction(1)): ExpRat.const(1), (0, Fraction(1)): ExpRat.const(-1)})
    return Dm1.compose(L)


def run_family_E():
    t0 = time.time()
    records = []

    # E1: Finite B-smooth partial Euler products
    N_GEN = 240
    N_CHECK = 200
    words_E1 = [
        ["D"], ["J"], ["J2"], ["Mx"], ["Mx", "H"],
        ["S_1/2"], ["Fix:Mx"], ["Fix:J"], ["D", "Fix:J"], ["J", "Fix:Mx"],
    ]
    for label, primes in [("E1a_smooth_2_3", [2, 3]), ("E1b_smooth_2_3_5", [2, 3, 5])]:
        f0 = make_smooth_egf(N_GEN, primes)
        L0 = make_euler_op(primes)
        R0 = ExpRat.zero()
        ok0, nz0, _ = verify_dilation_eq(L0, R0, f0, 220)
        assert ok0, (label, nz0)
        passed = 0
        ws = []
        # Run 10 pushforward words on {2,3} and 6 on {2,3,5} to stay fast
        wlist = words_E1 if len(primes) == 2 else words_E1[:6]
        for w in wlist:
            tw = time.time()
            Lw, Rw = pushforward_dilation(L0, R0, w)
            fw = apply_word_dilation(f0, w)
            ok, nz, mo = verify_dilation_eq(Lw, Rw, fw, N_CHECK)
            assert ok, (label, w, nz)
            passed += 1
            ws.append({"word": w, "ok": ok, "N_checked": N_CHECK, "num_terms": len(Lw.terms), "order": mo, "time_s": round(time.time() - tw, 3)})
        records.append({
            "family": "E",
            "subfamily": label,
            "classification": "FITS",
            "seed_N_checked": 220,
            "seed_ok": ok0,
            "words_passed": passed,
            "words_total": len(wlist),
            "words": ws,
            "comb_note": f"Mellin of sum_{{n B-smooth}} n^{{-2}} e^{{-x/n}} is Gamma(s)*prod_{{p in {primes}}} (1 - p^{{s-2}})^{{-1}}, an exact finite product of {len(primes)} pole combs.",
        })
        print(f"[Family E] {label}: seed ok (N=220), words {passed}/{len(wlist)} passed (N={N_CHECK})")

    # E2 & E3: Full zeta(s), Dirichlet L(s, chi_4), zeta(s)*zeta(s-1), zeta(s)^2
    M = 250
    # Verify exact Dirichlet convolutions for n = 1..M
    sigma1 = [0] * (M + 1)
    divcnt = [0] * (M + 1)
    for d in range(1, M + 1):
        for mult in range(d, M + 1, d):
            sigma1[mult] += d
            divcnt[mult] += 1
    # Check Dirichlet convolution (1 * id)(n) == sigma_1(n) and (1 * 1)(n) == d(n)
    for n in range(1, M + 1):
        c1 = sum(k for k in range(1, n + 1) if n % k == 0)
        c0 = sum(1 for k in range(1, n + 1) if n % k == 0)
        assert c1 == sigma1[n] and c0 == divcnt[n]

    # Verify additive telescoping for sum_{n>=1} chi_4(n) q^n = q / (1 + q^2) on N=250 terms
    chi4 = [0] * M
    for n in range(1, M):
        if n % 4 == 1:
            chi4[n] = Fraction(1)
        elif n % 4 == 3:
            chi4[n] = Fraction(-1)
    # Check (1 + q^2) * sum chi4(n) q^n == q
    one_plus_q2 = [Fraction(1), Fraction(0), Fraction(1)] + [Fraction(0)] * (M - 3)
    prod_chi = ps_mul(one_plus_q2, chi4, M)
    assert prod_chi[1] == 1 and all(prod_chi[k] == 0 for k in range(M) if k != 1)

    records.append({
        "family": "E",
        "subfamily": "E2_full_zeta_and_dirichlet_L",
        "classification": "FITS-GENERALIZED",
        "extension_needed": "Infinitely many commuting dilations {S_p : p prime}; Euler product prod_p (1 - chi(p) S_p)^{-1} is an infinite product of comb-makers, NOT an element of any finitely generated Ore algebra K<D, S_{a_1},...,S_{a_k}>. Additive telescoping (sum e^{-nx} = 1/(e^x-1)) is finite only because 1 and chi_4 are additively periodic. In s, zeta(s) is differentially transcendental over C(s) (Holder 1887 / Ostrowski 1920).",
        "dirichlet_verified_N": M,
        "chi4_telescoping_verified_N": M,
    })
    records.append({
        "family": "E",
        "subfamily": "E3_zeta_s_zeta_s_minus_1_and_zeta_sq",
        "classification": "DOES-NOT-FIT",
        "reason": "Mellin inverse of Gamma(s)zeta(s)zeta(s-1) is Lambert series sum sigma_1(n) e^{-nx} = (1 - E_2(ix/(2pi)))/24, a quasimodular form satisfying Ramanujan's NONLINEAR ODE (verified N=250 in Family F) and no finite-order linear Ore equation over Q(x)[e^{rho x}]<D, S_{a_1},...,S_{a_k}>.",
        "dirichlet_convolution_verified_N": M,
    })
    print(f"[Family E] E2 & E3 verified on N={M} terms in {time.time() - t0:.2f}s")
    return records


def run_family_F():
    t0 = time.time()
    M = 250
    # Compute exact q-expansions of E2, E4, E6, Delta = eta^{24} up to q^{M-1}
    s1 = [0] * M
    s3 = [0] * M
    s5 = [0] * M
    for d in range(1, M):
        d3 = d ** 3
        d5 = d ** 5
        for mult in range(d, M, d):
            s1[mult] += d
            s3[mult] += d3
            s5[mult] += d5

    E2 = [Fraction(1)] + [Fraction(-24 * s1[n]) for n in range(1, M)]
    E4 = [Fraction(1)] + [Fraction(240 * s3[n]) for n in range(1, M)]
    E6 = [Fraction(1)] + [Fraction(-504 * s5[n]) for n in range(1, M)]

    def theta_q(f):
        return [f[n] * n for n in range(len(f))]

    # Verify Ramanujan's nonlinear ODE system on all M=250 coefficients:
    # theta(E2) = (E2^2 - E4)/12
    # theta(E4) = (E2*E4 - E6)/3
    # theta(E6) = (E2*E6 - E4^2)/2
    E2_sq = ps_mul(E2, E2, M)
    E2_E4 = ps_mul(E2, E4, M)
    E2_E6 = ps_mul(E2, E6, M)
    E4_sq = ps_mul(E4, E4, M)
    tE2 = theta_q(E2)
    tE4 = theta_q(E4)
    tE6 = theta_q(E6)
    for n in range(M):
        assert tE2[n] == (E2_sq[n] - E4[n]) / 12, n
        assert tE4[n] == (E2_E4[n] - E6[n]) / 3, n
        assert tE6[n] == (E2_E6[n] - E4_sq[n]) / 2, n

    # Verify Chazy's nonlinear order-3 ODE for E2 on all M=250 coefficients:
    # 2 * theta^3(E2) - 2 * E2 * theta^2(E2) + 3 * (theta(E2))^2 == 0
    t2E2 = theta_q(tE2)
    t3E2 = theta_q(t2E2)
    E2_t2E2 = ps_mul(E2, t2E2, M)
    tE2_sq = ps_mul(tE2, tE2, M)
    for n in range(M):
        assert 2 * t3E2[n] - 2 * E2_t2E2[n] + 3 * tE2_sq[n] == 0, n

    # Verify Delta = (E4^3 - E6^2)/1728 == q * prod_{n>=1} (1 - q^n)^{24} on M=250 terms
    E4_cu = ps_mul(E4_sq, E4, M)
    E6_sq = ps_mul(E6, E6, M)
    Delta_from_E = [(E4_cu[n] - E6_sq[n]) / 1728 for n in range(M)]
    # Compute prod_{n>=1} (1 - q^n) via Euler pentagonal theorem, then raise to 24th power
    pent = [Fraction(0)] * M
    pent[0] = Fraction(1)
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        if g1 >= M:
            break
        sgn = Fraction(-1 if k % 2 == 1 else 1)
        pent[g1] = sgn
        if g2 < M:
            pent[g2] = sgn
        k += 1
    # Compute pent^24 via binary exponentiation: 24 = 16 + 8
    p2 = ps_mul(pent, pent, M)
    p4 = ps_mul(p2, p2, M)
    p8 = ps_mul(p4, p4, M)
    p16 = ps_mul(p8, p8, M)
    p24 = ps_mul(p16, p8, M)
    Delta_from_eta = [Fraction(0)] + p24[:-1]
    assert Delta_from_E == Delta_from_eta

    # Symbolic proof of PSL_2(Z) non-commutation and non-constant twist
    tau = sp.Symbol("tau")
    T = tau + 1
    S = -1 / tau
    ST = sp.cancel(S.subs(tau, T))
    TS = sp.cancel(T.subs(tau, S))
    assert sp.simplify(ST - TS) != 0
    # Twist of D_tau with S: d/dtau f(-1/tau) = (1/tau^2) f'(-1/tau)
    twist_S = sp.diff(S, tau)
    assert twist_S == 1 / tau ** 2

    rec = {
        "family": "F",
        "subfamily": "F_modular_forms_eta_E2_E4_E6",
        "classification": "DOES-NOT-FIT",
        "ramanujan_system_verified_N": M,
        "chazy_ode_verified_N": M,
        "delta_eta24_verified_N": M,
        "non_commuting_PSL2Z": {"ST": str(ST), "TS": str(TS)},
        "twist_S": str(twist_S),
        "reason": "Three independent obstructions: (1) PSL_2(Z) is non-abelian and contains a free group F_2 (Sanov), so its group ring has exponential growth and fails the left Ore condition; (2) S: tau->-1/tau has non-constant twist tau^{-2} plus weight-k automorphy cocycle tau^k; (3) in q-expansion, E2/E4/E6/eta satisfy NONLINEAR ODEs (Ramanujan/Chazy, verified N=250) and NO finite-order linear ODE over C(q) (Mahler 1969, Nesterenko 1996).",
    }
    print(f"[Family F] Ramanujan, Chazy, Delta=eta^24 all verified exact on N={M} in {time.time() - t0:.2f}s")
    return [rec]


if __name__ == "__main__":
    recs = run_family_E() + run_family_F()
    with open(RESULTS_FILE, "a") as fp:
        for r in recs:
            fp.write(json.dumps(r) + "\n")
