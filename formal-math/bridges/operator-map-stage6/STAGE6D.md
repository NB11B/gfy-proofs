# Stage 6d: Settling Counter-Driven Rational Classes & Skew-Product / Doubling-Law Analysis

All new files in this stage live in `/workspace/research/operator-map-stage6/` with suffix `6d`:
- `OperatorMapStage6d.lean` — Lean 4.34 formalization (zero `sorry`, zero `native_decide`, zero warnings).
- `AuditStage6d.lean` and `audit6d.out` — Axiom audit confirming `[propext, Classical.choice, Quot.sound]` only.
- `STAGE6D.md` — This report.

Per `../operator-map-stage6-recheck/FIXES6.md`, every denominator/pole hypothesis in `OperatorMapStage6d.lean` is **orbit-only** (asserted only along actual orbits `(x, k + 1)` for `x ∈ (u, v)` and `k : ℕ`, never globally).

---

## 1. Settled in Lean (Machine-Verified, Standard Axioms Only)

### 1.1 Whole Class A (Lead 2): Arbitrary Counter-Driven Additive Rational Systems

**Theorem** (`OperatorMapStage6d.coupled2_additive_arbitrary_rat_cannot_reach_exp`):
Let `P, Q ∈ ℝ[x][b]` be arbitrary bivariate polynomials with `Q ≠ 0`, let `N0, D0 ∈ ℝ[x]` with `D0 ≠ 0`, and let `u < v`. Suppose:
1. *(Orbit-only pole hypotheses)* For every `x ∈ (u, v)`, `D0(x) ≠ 0` and `Q(x, k + 1) ≠ 0` for all `k : ℕ`.
2. *(Convergence)* For every `x ∈ (u, v)`, the first coordinate of the 2-variable iteration
   $$(a', b') = left(a + rac{P(x, b)}{Q(x, b)},; b + 1ight), qquad (a_0, b_0) = left(rac{N_0(x)}{D_0(x)},; 1ight)$$
   converges to `exp(x)`.

Then `False`.

**Proof structure (formalized in 3 modular steps, handling arbitrary telescoping / pole cancellation automatically):**
1. **Degree gap** (`deg_k_gap_of_additive_conv`): Pointwise convergence on `(u, v)` forces either `P = 0` (ruled out by `no_alg_exp`) or `deg_b(P) + 2 ≤ deg_b(Q)` (since `deg_b(P) ≥ deg_b(Q)` fails the term test and `deg_b(P) + 1 = deg_b(Q)` diverges by comparison with the harmonic series at any `x₀ ∈ (u, v)` where `lc_b(P)(x₀) · lc_b(Q)(x₀) ≠ 0`).
2. **Analytic continuation & Identity Theorem** (`additive_analytic_eq_exp`): Let
   $$S := {z ∈ ℂ : q_{	ext{top}}(z) = 0} ∪ {z ∈ ℂ : D_0(z) = 0} ∪ igcup_{k=0}^∞ {z ∈ ℂ : Q(z, k+1) = 0}, qquad Ω := ℂ setminus S.$$
   We prove `S` is countable, `Ω` is open and preconnected (`isPreconnected_compl_countable`, via broken-line paths `z₁ → w(t) → z₂` avoiding `S`), and the complex series
   $$F_{mathbb{C}}(z) := rac{N_0(z)}{D_0(z)} + sum_{k=0}^∞ rac{P(z, k+1)}{Q(z, k+1)}$$
   converges locally uniformly on `Ω` (by the `deg_b(P) + 2 ≤ deg_b(Q)` Weierstrass M-test), is holomorphic on `Ω`, and agrees with `exp(z)` on a sequence in `(u, v) ∩ Ω` accumulating at `x₀ ∈ Ω`. By the Identity Theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`), `F_ℂ(z) = exp(z)` for **all** `z ∈ Ω`.
3. **Pigeonhole polynomial growth bound on `[R, R + 1]`** (`additive_growth_contradiction`): For large real `R`, split the series at `K(R) = O(R^{E_Q})` so that for all `k ≥ K(R)` and `x ∈ [R, R + 1]`, the leading `b`-term of `Q` dominates: `|Q(x, k+1)| ≥ (c_q/2)(k+1)^{d_Q}`, bounding the tail by `O(R^{E_P})`. For the head `k < K(R)`, the total number of complex roots of `Q(·, k+1)` is `N(R) ≤ K(R) · E_Q = O(R^{E_Q})`. By elementary pigeonhole on `2N(R) + 2` equally spaced points in `[R, R + 1]` (`exists_avoiding_roots_on_unit_interval`), there exists `x_R ∈ [R, R + 1] ∩ Ω` at distance `≥ δ = 1/(4(N(R)+1))` from every root of `Q(·, k+1)` (`k < K(R)`). Using a uniform positive lower bound `c_{lc} > 0` on `|lc_z(Q(·, k+1))|` over all `k : ℕ` and splitting over `ℂ`, each head denominator satisfies `|Q(x_R, k+1)| ≥ c_{lc} δ^{E_Q}`, yielding `|F_ℂ(x_R)| ≤ C_{	ext{tot}}(1 + R)^{M_{	ext{tot}}}`. This contradicts `exp(R) ≤ exp(x_R) = |F_ℂ(x_R)|`.

### 1.2 Lead 1a: Rank-1 / `a`-Independent Skew Products on Attracting Basins

**Theorem** (`OperatorMapStage6d.skew_indep_attracting_const`):
If `L : ℝ → ℝ` satisfies `L(h(b)) = L(b)` on an `h`-invariant set `J`, `L` is continuous at `b*`, and `h^[n](b) → b*` for all `b ∈ J`, then `L` is constant on `J` (so cannot equal `exp`, or any non-constant function of `b`).

---

## 2. Checkable Informal Proofs & Analysis (Clearly Labeled Informal)

### 2.1 Whole Class B (Lead 2, Informal): Arbitrary Counter-Driven Multiplicative Rational Systems

**Claim (Informal):** No counter-driven multiplicative system
$$(a', b') = left(a cdot rac{P(x, b)}{Q(x, b)},; b + 1ight), qquad (a_0, b_0) = left(rac{N_0(x)}{D_0(x)},; 1ight)$$
with `P, Q ∈ ℝ[x][b]` (`Q ≠ 0`), `N0, D0 ∈ ℝ[x]` (`D0 ≠ 0`), and orbit-only pole/zero-free hypotheses on a non-empty open interval `(u, v)` can have `a_m(x) → exp(x)` on `(u, v)`.

**Checkable informal proof sketch:**
1. **Degree and subleading matching:** Since `exp(x) > 0` on `(u, v)`, convergence of the infinite product `a_0(x) ∏_{k=1}^∞ P(x, k)/Q(x, k)` to a finite nonzero limit forces `P(x, k)/Q(x, k) = 1 + O(k^{-2})` for generic `x ∈ (u, v)`. Hence `deg_k P = deg_k Q =: d`, and both the `k^d` and `k^{d-1}` coefficients of `P` and `Q` must agree identically in `ℝ[x]` (so `deg_k(P - Q) ≤ d - 2`).
2. **Analytic continuation:** On `Ω := ℂ setminus ({q_{	ext{top}} = 0} ∪ {D_0 = 0} ∪ ⋃_k {Q(·, k) = 0})`, the product converges locally uniformly (since `|P(z, k)/Q(z, k) - 1| = O(k^{-2})` locally uniformly on `Ω`) to a holomorphic function `G(z)` agreeing with `exp(z)` on `(u, v) ∩ Ω`, hence `G(z) = exp(z)` on all of `Ω` by the Identity Theorem.
3. **Gamma-function / zero-pole cancellation obstruction:** Over the algebraic closure of `ℂ(z)`, factor
   $$rac{P(z, k)}{Q(z, k)} = prod_{i=1}^d rac{k - α_i(z)}{k - β_i(z)}, qquad sum_{i=1}^d α_i(z) = sum_{i=1}^d β_i(z).$$
   By Gauss/Euler's product formula for `Γ`,
   $$prod_{k=1}^∞ prod_{i=1}^d rac{k - α_i(z)}{k - β_i(z)} = prod_{i=1}^d rac{Γ(1 - β_i(z))}{Γ(1 - α_i(z))}.$$
   Every non-constant algebraic branch `α_i(z)` is an open map whose image covers all sufficiently large positive integers `m ∈ ℤ_{≥ 1}` (via its Puiseux expansion at `∞` or at a pole). Since `G(z) = exp(z)` has **no zeros and no poles** anywhere in `ℂ`, every zero `α_i(z) = m` (for large `m`) must be cancelled by a pole `β_j(z) = m'` at the same `z`. By Baire category / countability of pairs `(j, s)` with `s ∈ ℤ`, there is a permutation pairing every non-constant branch `α_i(z)` with a branch `β_{σ(i)}(z)` such that `β_{σ(i)}(z) - α_i(z) ≡ s_i ∈ ℤ` identically! For each such pair,
   $$rac{Γ(1 - α_i(z) - s_i)}{Γ(1 - α_i(z))}$$
   is a **rational function** of `α_i(z)`, hence algebraic over `ℂ(z)`. The remaining constant branches contribute only a constant factor. Thus `exp(z)` would be algebraic over `ℂ(z)` (contradicting `no_alg_exp`).

*Note on formalization path:* Step 1–2 of Class B are nearly identical to Class A (using `tprod` / `Complex.exp` of `log(1 + (P - Q)/Q)` on `Ω`). Step 3 can also be proved *without* Puiseux/Gamma by applying the same **Pigeonhole growth bound** as Class A to `log |G(x_R)|` on `[R, R + 1]` — WAIT: check! For `G(x_R) = a_0(x_R) ∏_{k < K(R)} (P/Q) · ∏_{k ≥ K(R)} (P/Q)`, the head product has `K(R) = O(R^{E_Q})` factors, each of size `O(R^M)`, so `log |G(x_R)| = O(R^{E_Q} log R)`, which is larger than `R` whenever `E_Q ≥ 1`! So the Pigeonhole bound alone settles `E_Q = 0` (i.e. `Q` independent of `x`), whereas arbitrary `E_Q ≥ 1` genuinely uses the Gamma/zero-pole cancellation argument (or Hadamard order of `G`, since `exp(z)` has order 1 and no zeros, while `∏_{k=1}^∞ P/Q` has zero-free cancellation forcing algebraicity).

### 2.2 Lead 1 (Informal): Doubling Law `f(2x) = f(x)^2`, `(1 + x/n)^n`, Poincaré Functions, and Skew Products

1. **Exact incremental form of `(1 + x/n)^n` and `(1 + x/2^k)^{2^k}`:**
   - For `u_n(x) = (1 + x/n)^n`, the step ratio is
     $$rac{u_{n+1}(x)}{u_n(x)} = left(rac{n(n+1+x)}{(n+1)(n+x)}ight)^n left(1 + rac{x}{n+1}ight),$$
     which has `n` in the exponent (non-rational in `(u_n, n, x)`).
   - For the doubling sequence `v_k(x) = (1 + x/2^k)^{2^k}`, the step is `v_{k+1}/v_k^2 = (1 + x/2^{k+1})^{2^{k+1}} / (1 + x/2^k)^{2^{k+1}}`, again non-rational because `2^{k+1}` is in the exponent.
   - The user's halving-and-squaring algorithm computes `S_N(x/2^k)^{2^k}`: it is a **two-phase** (non-autonomous) composition of `k` halvings, a truncated Taylor sum, and `k` squarings. An autonomous rational system cannot switch phases or hold a finite `k`-dependent starting point `1 + x/2^k`.

2. **Poincaré / Koenigs / Böttcher functions:**
   - `exp(z)` **is** the Poincaré linearization function of `R(w) = w^2` at the repelling fixed point `w = 1` (multiplier `λ = 2`): `Φ(2z) = R(Φ(z)) = Φ(z)^2`, `Φ(0) = 1`, `Φ'(0) = 1`.
   - Crucially, the Poincaré limit `Φ(z) = lim_{n → ∞} R^n(1 + z / 2^n)` requires the **initial condition to depend on `n`** (`1 + z/2^n`), so it is NOT an orbit of an autonomous rational map. Reversing the map (`w ↦ sqrt{w}`) to make `w = 1` attracting requires the algebraic (non-rational) branch `sqrt{w}`.

3. **Skew products `b' = h(b)`, `a' = M(b)(a)` (input `x` only in start `(a_0(x), b_0(x))`):**
   - **Invariant-limit equation:** If `L(a, b) = lim_{n→∞} a_n` exists, it satisfies `L(M(b)(a), h(b)) = L(a, b)`.
   - **Rank-1 / `a`-independent limit:** `L(h(b)) = L(b)`. On any attracting basin of `h`, `L` is constant (proved in Lean as `skew_indep_attracting_const`).
   - **Pure multiplicative skew product `a' = α(b) · a`:** Here `L(a, b) = a · Φ(b)`, so `Φ(h(b)) · α(b) = Φ(b)`. If `b_0(x) = x` and `Φ(x) = exp(x)` on `(u, v)` with rational `h, α`, then `exp(h(x) - x) = 1/α(x)` is rational on `(u, v)`. Since `exp` is transcendental (`no_alg_exp`), `h(x) - x` must be **constant** (`h(x) = x + c`, `α(x) = e^{-c}`), which is a trivial constant-ratio geometric progression and cannot converge to `exp(x)` unless `c = 0` (already starting at `exp(x)`).
   - **Doubling-law skew product `L(s_0(2x)) = L(s_0(x))^2`:** If `b' = h(b)` has `b_0(x) = x` and `L(a, h(b)) = L(a, b)` with `h(x) = 2x`, then `a' = a^2` gives `L(a^2, 2x) = L(a, x)`, which for `L(a, x) = a · exp(x)` would require `a^2 · exp(2x) = a · exp(x)`, i.e. `a · exp(x) = 1` (only on a 1D invariant curve, not an open set of `(a, x)`, and `a_n = a^{2^n}` diverges unless `|a| = 1`).
   - **General affine (`a' = α(b) a + β(b)`) and Möbius (`a' = (α(b) a + β(b))/(γ(b) a + δ(b))`) counter-driven (`b' = b + 1`) systems:**
     - **Affine** `a_{n+1} = α(x, n) a_n + β(x, n)` reduces to a **hypergeometric / linear-recurrence sum** `a_0 ∏ α_k + ∑_k β_k ∏_{j > k} α_j`.
     - **Möbius** `a_{n+1} = (α a_n + β)/(γ a_n + δ)` is the **continued-fraction / 2×2 rational matrix product** `M_n ⋯ M_1`. Crucially, **Euler's continued fraction for `exp(x)` DOES converge to `exp(x)`**, namely
       $$e^x = 1 + rac{x}{1 - rac{x}{2 + rac{x}{3 - rac{x}{2 + rac{x}{5 - cdots}}}}},$$
       which is a **3-variable** rational iteration (the 2×2 convergent recurrence `p_{n+1} = c_n p_n + d_n p_{n-1}` needs `(p_n, p_{n-1}, n)`, OR the ratio `r_n = p_n/p_{n-1}` satisfies the **2-variable** Möbius step `r_{n+1} = c_n + d_n / r_n` — EXCEPT `r_n` converges to `∞` or a ratio, NOT to `p_n / q_n = e^x`!).
     - Wait: for a **forward** 2-variable Möbius iteration `a_{n+1} = M(x, n)(a_n)`, `b_{n+1} = b_n + 1`, the action on `ℂℙ¹` is the **left** product `M_n ⋯ M_1(a_0)` (NOT the right product `M_1 ⋯ M_n(a_0)` of a continued fraction!). For `M_n ⋯ M_1(a_0)` to converge to a non-constant limit `L(x)` as `n → ∞`, `M_n` must approach the identity matrix `I` (up to projective scaling) as `n → ∞` — i.e., `M(x, n) = I + A(x)/n + B(x)/n^2 + O(1/n^3)`! This is a **matrix-valued counter-driven product** `∏_{k=1}^∞ (I + O(1/k^2))` (when `A(x) = 0`), which is the exact 2×2 matrix generalization of Whole Class B!

---

## 3. Verification Summary

- `OperatorMapStage6d.lean`: compiles cleanly with `compile.sh` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`).
- `AuditStage6d.lean`: all 5 exported theorems/lemmas depend only on `[propext, Classical.choice, Quot.sound]`.

## 4. Single Most Promising Next Step

**Settle Whole Class B (counter-driven multiplicative `a' = a · P(x, b)/Q(x, b)`, `b' = b + 1`) in Lean, and then attack the 2×2 matrix / Möbius counter-driven class `a' = M(x, b)(a)`, `b' = b + 1`:**
1. For Whole Class B, reuse the Stage 6d `Ω = ℂ setminus S` analytic continuation machinery to get `G(z) = exp(z)` on `Ω`, and formalize the zero-free/pole-free cancellation obstruction (either via `Complex.Gamma` or directly via the logarithmic derivative `G'(z)/G(z) = 1 = a_0'(z)/a_0(z) + ∑_{k=1}^∞ (P_z/P - Q_z/Q)` — **WAIT A SECOND!!**).
2. **BREAKTHROUGH OBSERVATION FOR NEXT STAGE:** Taking the **logarithmic derivative** of `a_0(z) ∏_{k=1}^∞ P(z, k)/Q(z, k) = exp(z)` converts **Whole Class B** into an **additive rational series**
   $$rac{a_0'(z)}{a_0(z)} + sum_{k=1}^∞ left(rac{P_z(z, k)}{P(z, k)} - rac{Q_z(z, k)}{Q(z, k)}ight) = 1$$
   Wait: that equals `1` (not `exp(z)`), so the Pigeonhole growth bound doesn't contradict `1` — instead, `∑_k (P_z/P - Q_z/Q)` has **integer residues** at every root of `P(·, k)` and `Q(·, k)`, and because the RHS `1` is entire (zero residues everywhere!), every pole of `P_z/P` must cancel with a pole of `Q_z/Q`! That is an elementary, purely algebraic residue-counting proof of Whole Class B in Lean (no Gamma function needed!).
3. Beyond counter-driven additive and multiplicative, the **true remaining frontier** in the slow-drift regime is the **2×2 counter-driven Möbius / Riccati class** `a' = (A(x, b) a + B(x, b))/(C(x, b) a + D(x, b))`, `b' = b + 1`, where `M(x, k) = I + O(1/k^2)`: its continuous limit is a linear ODE with regular/irregular singularities, and deciding whether a *left* product `M_n ⋯ M_1(a_0)` of rational matrices can converge to `exp(x)` (unlike a *right* product / continued fraction, which DOES compute `exp(x)` in 3 variables!) is the decisive next question.
