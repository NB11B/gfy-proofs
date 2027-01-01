# Research Notes: Structure Universality Across Mathematics

**Workspace:** `/workspace/research/structure-universality/`
**Date:** 2027-01-01 EST
**Goal:** Rigorously test whether the 3-part structure found for Cantor/Takagi fractal series (SEED in an Ore algebra, PUSHFORWARD by fixed algebraic rules, COMB/RESOLVENT under Mellin) carries over to mathematics more broadly. Negative results are results.
**Rules:** Exact fractions and symbols only (no decimals except timings). Label every claim: `[proved]`, `[verified on N terms]`, `[conjecture]`, or `[literature]`.

## Plan of Experiments

1. **Family A (Other self-similar seeds):**
   - A1: Unequal-weight Cantor (p = 1/3, scale 1/3) — test in Q(x)[e^{rho x}]<D, S_a>.
   - A2: Two-map incommensurate IFS (scales 1/2 and 1/3, weights 1/2, 1/2) — test multi-base seed + pushforward + quasi-periodic Mellin poles.
   - A3: Weierstrass-type function: (i) actual Weierstrass sum 2^{-n} cos(2^n x) (analytic/Mellin/Ore equation vs non-existence of Taylor series at 0), (ii) power-series analog sum 2^{-n} cos(2^{-n} x) (exact pushforward on >= 200 terms).
   - A4: de Rham / Lebesgue singular function L_{1/3} (measure moments & function moments) — test in Q(x)[e^{rho x}]<D, S_{1/2}>.
   - A5: Minkowski's ?(x) — prove exact functional equation for Stieltjes transform G(z) = int_0^1 d?(t)/(1+zt) involving non-commuting Mobius substitutions z -> z+1 and z -> 1/(z+1); test failure of affine dilation / comb structure.

2. **Family B (q-series):**
   - B1: q-Pochhammer / partition bivariate P(x; q) = (qx; q)_inf^{-1} (and contrast with univariate P(q) = (q; q)_inf^{-1}).
   - B2: Partial Jacobi theta / Tschakaloff theta_+(x; q) = sum_{n>=0} q^{n(n-1)/2} x^n.
   - B3: Rogers-Ramanujan G(x; q) = sum_{n>=0} q^{n^2} x^n / (q; q)_n and H(x; q) = sum_{n>=0} q^{n(n+1)} x^n / (q; q)_n.
   - B4: q-exponentials e_q(x) and E_q(x).
   - Pushforward under both q-operators (D_q, J_q, sigma_q, M_x) and ordinary D, J, H, Fix.

3. **Family C (Mahler functions, sigma: x -> x^2, non-constant twist D*sigma = 2x*sigma*D):**
   - C1: Thue-Morse prod_{n>=0} (1 - x^{2^n}).
   - C2: Lacunary series sum_{n>=0} x^{2^n}.
   - C3: Stern's diatomic sequence sum_{n>=0} s(n+1) x^n.
   - C4: Baum-Sweet sum_{n>=0} b_n x^n.
   - C5: Rudin-Shapiro sum_{n>=0} r_n x^n.
   - Build `engine_general.py` supporting non-constant twist D*sigma_k = k*x^{k-1}*sigma_k*D (and show equivalence to constant twist theta*sigma_k = k*sigma_k*theta with theta = xD); test pushforward on 15-20 words each + exact Laplace-Mellin comb.

4. **Family D (Classical special functions, rho = 0, no sigma, Weyl algebra Q(x)<D>):**
   - D1: e^x, D2: Bessel J_0(x), D3: Airy Ai_1(x), D4: 2F1(1/2, 1/2; 1; x), D5: Legendre P_{1/2}(x), D6: Catalan C(x) & central binomial (1-4x)^{-1/2}.
   - Control test: restrict engine to rho = 0 and confirm holonomic closure + pushforward on 15-20 words.

5. **Family E (Number theory via Mellin / Dirichlet):**
   - E1: Finite B-smooth partial Euler products zeta_B(s) = prod_{p<=B} (1 - p^{-s})^{-1} (FITS multi-base Ore algebra).
   - E2: Full zeta(s) and Dirichlet L(s, chi) — infinite commuting dilations {S_p}; contrast additive telescoping (sum e^{-nx} = 1/(e^x-1)) with multiplicative infinite Euler product and Holder's theorem.
   - E3: zeta(s)zeta(s-1) (divisor sum sigma_1(n) / Lambert series / quasimodular E_2) and zeta(s)^2 (d(n)).

6. **Family F (Modular forms — optional / time permitting):**
   - eta(tau), E_2, E_4, E_6 under PSL_2(Z) (tau -> tau+1, tau -> -1/tau).
   - Document exact algebraic obstructions: non-abelian group with free subgroup F_2 (no Ore condition), non-constant twist tau^{-2} + automorphy factor, nonlinear Ramanujan ODEs.

## Progress Log
- Initialized workspace and reviewed PATTERNS_v2.md, AUDIT.md, PROOFS.md, COMB.md, ore_engine_v2.py, series_ops.py.

## Final Completion Summary (2027-01-01 EST)
- All 6 experimental suites (Families A–F) completed with exit code 0.
- `results.jsonl` contains 29 records; 352/352 pushforward words passed independent exact rational verification (N >= 200; seeds N >= 205..260).
- Wrote `UNIVERSALITY.md` with full classification table, exact seed and pushforward examples, minimal common structure statement, and the 4 concrete obstructions.

