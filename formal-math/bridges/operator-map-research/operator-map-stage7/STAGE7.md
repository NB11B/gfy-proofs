# Stage 7: Integral Operators Acting on Functions and Operators

Files in `/workspace/research/operator-map-stage7/`:
- `OperatorMapStage7.lean` — 18 Lean 4 theorems (exit code 0, zero `sorry`, zero `native_decide`, zero warnings).
- `AuditStage7.lean` & `audit7.out` — axiom audit confirming `[propext, Classical.choice, Quot.sound]` only.
- `test7.py` & `test7.out` — 60-digit `mpmath` verifications reported as exact rational bounds `< 1/N`.
- `STAGE7.md` — this map and analysis.
- No commit or push was made; the `gfy-proofs` clone was not touched.

All constants and bounds below are fractions or symbols only (no decimals). Every claim is labeled: **[Lean]** = proved in Lean 4, **[num]** = numerical verification, **[informal]** = pen-and-paper reasoning, not formalized.

---

## 1. Higher-Order Fixed Points of the Volterra Operator `J`

Let `(J f)(x) = ∫_0^x f(t) dt` (`OperatorMapStage6h.volterra`). Iterating `J` gives the `k`-fold Volterra operator `J^k`.

### Proved in Lean **[Lean]**
| Target | Fixed-Point Equation | Lean Theorem | Uniqueness |
|---|---|---|---|
| `e^{λ x}` | `f = 1 + λ J f` | `volterra_exp_scaled_fixed` | `volterra_k_fixed_point_unique` (`k = 1, c = λ`) |
| `cosh(x)` | `f = 1 + J^2 f` | `volterra_cosh_fixed` | `volterra_k_fixed_point_unique` (`k = 2, c = +1`) |
| `sinh(x)` | `f = x + J^2 f` | `volterra_sinh_fixed` | `volterra_k_fixed_point_unique` (`k = 2, c = +1`) |
| `cos(x)` | `f = 1 - J^2 f` | `volterra_cos_fixed` | `volterra_k_fixed_point_unique` (`k = 2, c = -1`) |
| `sin(x)` | `f = x - J^2 f` | `volterra_sin_fixed` | `volterra_k_fixed_point_unique` (`k = 2, c = -1`) |
| General `f = g + c J^k f` (`k ≥ 1`) | unique among continuous `f : ℝ → ℝ` | `volterra_k_fixed_point_unique` | proved directly from `volterra_iterate_bound_local` |

**Why uniqueness holds uniformly [Lean]:** If `f_1, f_2` are continuous solutions of `f = g + c J^k f`, their difference `d = f_1 - f_2` satisfies `d = c^n J^{k n} d` for all `n : ℕ`. On any compact interval `[-R, R]` where `|d| ≤ M`, `volterra_iterate_bound_local` gives `|d(x)| ≤ M |c|^n R^{k n} / (k n)! → 0` as `n → ∞`, forcing `d(x) = 0`.

**General linear constant-coefficient ODEs [informal]:** Any `k`-th order ODE `y^{(k)} + a_{k-1} y^{(k-1)} + … + a_0 y = h(x)` with initial values `y^{(j)}(0) = y_j` integrates `k` times to a single fixed-point equation
```
y = P_{<k}(x) + J^k h - (a_{k-1} J + a_{k-2} J^2 + … + a_0 J^k) y,
```
where `P_{<k}(x) = ∑_{j=0}^{k-1} y_j x^j / j!`. Because `Q(J) = ∑_{j=1}^k a_{k-j} J^j` has no constant term, `Q(J)` is quasinilpotent on `C[-R, R]`, so `(I + Q(J))^{-1}` exists everywhere and every constant-coefficient linear ODE solution is the unique fixed point of a polynomial in `J`.

**Numerical check [num] (`test7.out`):** At `x = 1`, `N = 20` iterations of `f_{n+1} = g + c J^2 f_n` match `cosh(1)`, `cos(1)`, `sinh(1)`, `sin(1)` to better than `1 / 10^{51}`.

---

## 2. Resolvent and Neumann Series: `exp` as an Operator Inverse

Because `J` is quasinilpotent (`‖J^n‖ ≤ R^n / n!` on `C[-R, R]`), the spectrum of `J` is `{0}`, so `I - λ J` is invertible for **every** scalar `λ`. Its inverse (the resolvent) is the Neumann series:
```
(I - λ J)^{-1} = ∑_{n=0}^∞ λ^n J^n.
```
Applying this operator inverse to the constant function `1` yields `e^{λ x}`. This makes precise the earlier intuition of `exp` as **"the opposite of a root"**: solving `y' = λ y, y(0) = 1` is inverting the linear operator `I - λ J` on function space.

### Proved in Lean **[Lean]**
- `neumann_resolvent_identity`: For any continuous `g`, the partial sum `S_n(λ, g) = ∑_{k=0}^n λ^k J^k g` satisfies the exact algebraic telescoping identity
  ```
  (I - λ J)(S_n(λ, g))(x) = g(x) - λ^{n+1} (J^{n+1} g)(x).
  ```
- `neumann_resolvent_residual_tendsto_zero`: For every continuous `g`, `(I - λ J)(S_n(λ, g))(x) → g(x)` as `n → ∞`.
- `neumann_applied_one_eq_exp_partial`: `S_n(λ, 1)(x) = ∑_{k=0}^n (λ x)^k / k!`.
- `neumann_applied_one_tendsto_exp`: `S_n(λ, 1)(x) → e^{λ x}` for all `λ, x ∈ ℝ`.

**Numerical check [num] (`test7.out`):** At `x = 1, N = 20`, `|S_{20}(λ, 1)(1) - e^λ|` is `< 1/48773396185794559168` for `λ = 1`, `< 1/53417679231033184438` for `λ = -1`, `< 1/22156792581894` for `λ = 2`, and `< 1/104712799821382499574828753` for `λ = 1/2`.

---

## 3. Fractional Integrals `J^α`, Semigroup Law, and Mittag-Leffler Functions

By Cauchy's repeated-integration formula, for integer `n ≥ 1`,
```
(J^n f)(x) = (1 / (n - 1)!) ∫_0^x (x - t)^{n - 1} f(t) dt = (1 / Γ(n)) ∫_0^x (x - t)^{n - 1} f(t) dt.
```
Replacing `n` by any real `α > 0` defines the **Riemann–Liouville fractional integral** **[informal]**:
```
(J^α f)(x) = (1 / Γ(α)) ∫_0^x (x - t)^{α - 1} f(t) dt,    J^α 1 (x) = x^α / Γ(α + 1).
```
- **Operator-on-operator semigroup law:** `J^α ∘ J^β = J^{α + β}` for `α, β > 0` (follows from the Beta-function identity `∫_0^1 (1 - u)^{α - 1} u^{β - 1} du = Γ(α) Γ(β) / Γ(α + β)`) **[informal]**.
  - For natural orders `m, n : ℕ`, both `J^m ∘ J^n = J^{m + n}` (`volterra_semigroup_nat`), the power rule `J^n(t^m / m!) = x^{n+m} / (n+m)!` (`volterra_pow_rule_nat`), and the Gamma bridge `J^n 1 (x) = x^n / Γ(n + 1)` (`volterra_one_eq_gamma`) are proved **[Lean]**.
- **Fractional-growth fixed point (Mittag-Leffler):** The fixed point of `f = 1 + J^α f` is the **Mittag-Leffler function** **[informal]**:
  ```
  E_α(x^α) = ∑_{n=0}^∞ x^{α n} / Γ(α n + 1).
  ```
  Special cases:
  - `α = 1`: `E_1(x) = e^x` **[Lean]** (`picardIter_tendsto_exp`),
  - `α = 2`: `E_2(x^2) = cosh(x)` **[Lean]** (`volterra_cosh_fixed` + `volterra_k_fixed_point_unique`),
  - `α = 1/2`: `E_{1/2}(√x) = e^x (1 + erf(√x))` **[informal + num]**.

**Numerical check [num] (`test7.out`):** At `x = 1`, `|E_{1/2}(1) - e (1 + erf(1))| < 1/63384420385205592446978546` (`N = 50`), `|E_1(1) - e| < 1/7966125170346666289831789013237984` (`N = 30`), `|E_2(1) - cosh(1)| < 1/10^{51}` (`N = 20`), and the Beta-function semigroup identity `J^{1/2}(J^{1/2} 1)(1) = 1` holds with error `0 (exact)`.

---

## 4. Operator Exponential `exp(t J)` and Dyson Time-Ordered Exponential (Quantum Bridge) **[informal + num]**

### 4A. Operator Exponential `exp(t J)`
Since `J` is bounded and quasinilpotent on `C[-R, R]`, the operator exponential converges in operator norm for every `t ∈ ℝ`:
```
exp(t J) = ∑_{n=0}^∞ (t^n / n!) J^n.
```
- **Action on `1`:** `(exp(t J) 1)(x) = ∑_{n=0}^∞ (t x)^n / (n!)^2 = I_0(2 √(t x))` (modified Bessel function of order `0`).
- **Integral kernel:** For `n ≥ 1`, `(J^n f)(x) = ∫_0^x ((x - s)^{n-1} / (n - 1)!) f(s) ds`, so
  ```
  (exp(t J) f)(x) = f(x) + ∫_0^x K_t(x, s) f(s) ds,    K_t(x, s) = ∑_{n=1}^∞ (t^n (x - s)^{n-1}) / (n! (n - 1)!) = √(t / (x - s)) I_1(2 √(t (x - s))).
  ```
- **Numerical check [num] (`test7.out`):** At `t = 1, x = 1, N = 20`, `|∑_{n=0}^{20} 1/(n!)^2 - I_0(2)| < 1/2604892171752922248795145089745906283744`.

### 4B. Time-Ordered Exponential (Dyson Series) as Picard Iteration on Operators
For a (possibly time-dependent) Hamiltonian `H(t)` acting on a Hilbert space, the Schrödinger evolution operator `U(t)` satisfies `i dU/dt = H(t) U(t)`, `U(0) = I`. Integrating turns this into **Picard iteration on operators**:
```
U(t) = I - i ∫_0^t H(s) U(s) ds.
```
Iterating from `U_0(t) = I` produces the **Dyson series**:
```
U(t) = I + ∑_{n=1}^∞ (-i)^n ∫_0^t ds_1 ∫_0^{s_1} ds_2 ⋯ ∫_0^{s_{n-1}} ds_n H(s_1) H(s_2) ⋯ H(s_n) = 𝒯 exp(-i ∫_0^t H(s) ds).
```
- When `H` is time-independent (e.g., a qubit Hamiltonian `H = (1/2) (n · σ)` on the Bloch sphere), `H(s_j)` commute at all times, so the simplex integral evaluates to `t^n / n!` and the Dyson series collapses to the unitary rotation `U(t) = e^{-i H t} = cos(t/2) I - i sin(t/2) (n · σ)`.
- **Numerical check [num] (`test7.out`):** For `H = (1/2) σ_x`, `N = 20` Dyson-Picard terms match `e^{-i H t}` and unitarity `U_N^† U_N = I` to better than `1/10^{26}` at `t = 1` and `1/10^{21}` at `t = π / 2`.

---

## 5. `ln` as an Integral Operator & Rebuild Check Against the 28-Function Catalog

### Direct Integral Definitions **[Lean]**
- `ln_as_integral_operator`: `∀ x > 0, ∫_1^x (1 / t) dt = ln(x)`.
- `ln_one_add_as_volterra`: `∀ x > -1, J(t ↦ 1 / (1 + t))(x) = ln(1 + x)`.
- `exp_inv_ln_integral`: `exp(∫_1^x (1 / t) dt) = x` (`x > 0`) and `∫_1^{exp y} (1 / t) dt = y` (`y ∈ ℝ`).
- `arctan_as_volterra`: `∀ x ∈ ℝ, J(t ↦ 1 / (1 + t^2))(x) = arctan(x)`.

### How the Integral Primitive Collapses the Counter Problem **[informal]**
In Stages 6–6h, discrete rational iteration over `ℚ` needed **3 state variables** (2 accumulators + 1 counter `k' = k + 1`) to compute `e^x`, `ln x`, or `arctan x`, and in 2 variables no single `ℚ`-rational rule for `e^x` was found. Introducing the Volterra integral `J` as a primitive eliminates the counter completely:
- `ln(1 + x)` and `arctan(x)` are **single applications** of `J` to rational functions (`1 / (1 + t)` and `1 / (1 + t^2)`) — no iteration at all!
- `exp`, `sin`, `cos`, `sinh`, `cosh` are **clock-free fixed points** of `I ± J` and `I ± J^2` (or `exp` is the inverse of `ln`).

### Full Check Against the Stage 6/6b 28-Function Catalog
The 28 catalog operators from `stage4_analysis_lib.ALL_OPS` (`STAGE6.md` / `STAGE6B.md`) are:
`add, arccos, arcosh, arcsin, arctan, arsinh, artanh, avg, cos, cosh, div, exp, half, hypot, inv, ln, logx, minus, mul, pow, sigma, sin, sinh, sqr, sqrt, sub, tan, tanh`.

With `{J, div, mul, sub}` (and constants `1`, or `{J, mul, sub}` once `inv`/`div` is available — note `{div, mul, sub}` already generates `add, avg, half, inv, minus, sqr, sqrt, hypot` strictly by Stage 6/6b):

| Group (count) | Operators | How reached from `J` + `{div, mul, sub}` | Proof status |
|---|---|---|---|
| Algebraic / arithmetic (10) | `add, avg, div, half, hypot, inv, minus, mul, sqr, sub` | From `{div, mul, sub}` (and `sqrt`/`hypot` via Heron or `exp((1/2) ln)`) | **[Lean]** (Stages 5–6) |
| Direct `J` on rationals (2) | `ln, arctan` | `J(1/(1+t))(x - 1)` and `J(1/(1+t^2))(x)` | **[Lean]** (Stage 7) |
| `J` fixed points (5) | `exp, cos, sin, cosh, sinh` | Fixed points of `1 + J`, `1 - J^2`, `x - J^2`, `1 + J^2`, `x + J^2` (also `exp = ln^{-1}`) | **[Lean]** (Stage 7) |
| Ratios & logistic (3) | `tan, tanh, sigma` | `sin / cos`, `sinh / cosh`, `1 / (1 + exp(-x))` | **[Lean]** (Stages 5–6 composition) |
| Power & general log (2) | `pow, logx` | `exp(y * ln x)`, `ln b / ln a` | **[Lean]** (Stages 5–6 composition) |
| Square root (1) | `sqrt` | `exp((1/2) ln x)` or Heron iteration in `{div, mul, sub}` | **[Lean]** (Stages 5–6) |
| Remaining inverse trig/hyp (5) | `arcsin, arccos, artanh, arsinh, arcosh` | `arcsin(x) = 2 arctan(x / (1 + √(1 - x^2)))`, `arccos(x) = arcsin(1) - arcsin(x)`, `artanh(x) = (1/2) ln((1+x)/(1-x))` (or `J(1/(1-t^2))`), `arsinh(x) = ln(x + √(x^2 + 1))`, `arcosh(x) = ln(x + √(x^2 - 1))` | **[Lean]** (Stages 5–6) |
| **Total** | **28 / 28** | **Complete coverage of the 28-function catalog** | **[Lean]** (componentwise) |

*(Note: `{J, mul, sub}` WITHOUT `div` cannot form `1/t` or `1/(1+t^2)` directly, so `div` — or an inversion primitive — is still needed to get `ln, arctan, tan, tanh, sigma, logx` directly, though `{J, mul, sub}` alone already reaches `exp, sin, cos, sinh, cosh` and all polynomial-in-`J` ODE solutions!)*

---

## 6. Stage 7 Operator Map & Open Items

### Operator → Reach → Proof Status Map

| Operator / Construction | What it reaches | Proof status |
|---|---|---|
| `J f = ∫_0^x f` on `1` (`J^n 1`) | Monomials `x^n / n! = x^n / Γ(n + 1)`; semigroup `J^m J^n = J^{m+n}` | **[Lean]** (`volterra_pow_rule_nat`, `volterra_one_eq_gamma`, `volterra_semigroup_nat`) |
| Fixed point `f = 1 + λ J f` | `e^{λ x}` (unique continuous) | **[Lean]** (`volterra_exp_scaled_fixed`, `volterra_k_fixed_point_unique`) |
| Fixed points `f = g ± J^2 f` (`g ∈ {1, x}`) | `cosh, sinh, cos, sin` (unique continuous) | **[Lean]** (`volterra_cosh_fixed`, `volterra_sinh_fixed`, `volterra_cos_fixed`, `volterra_sin_fixed`, `volterra_k_fixed_point_unique`) |
| Fixed points `f = g + Q(J) f` (polynomial `Q`, `Q(0) = 0`) | All linear constant-coefficient ODE solutions | **[informal]** (monomial `c J^k` uniqueness is **[Lean]**) |
| Resolvent `(I - λ J)^{-1} = ∑ λ^n J^n` | `e^{λ x}` on `1`; exact residual `→ 0` for every continuous `g` | **[Lean]** (`neumann_resolvent_identity`, `neumann_applied_one_tendsto_exp`, `neumann_resolvent_residual_tendsto_zero`) |
| Riemann–Liouville `J^α` (`α > 0`) & `f = 1 + J^α f` | Mittag-Leffler `E_α(x^α)` (`α = 1/2`: `e^x(1 + erf(√x))`, `α = 1`: `e^x`, `α = 2`: `cosh x`) | **[informal + num]** (natural `α ∈ ℕ` is **[Lean]**) |
| Operator exponential `exp(t J)` | Modified Bessel `I_0(2√(tx))` on `1`; kernel `√(t/(x-s)) I_1(2√(t(x-s)))` | **[informal + num]** |
| Dyson-Picard `U = I - i ∫_0^t H(s) U(s) ds` | Time-ordered unitary evolution `𝒯 exp(-i ∫ H)`; Bloch-sphere rotations `e^{-i H t}` | **[informal + num]** |
| `J` on rational integrands `1/(1+t)`, `1/(1+t^2)` | `ln(1+x)`, `ln x` (from `1`), `exp = ln^{-1}`, `arctan x` | **[Lean]** (`ln_as_integral_operator`, `ln_one_add_as_volterra`, `exp_inv_ln_integral`, `arctan_as_volterra`) |
| `{J, div, mul, sub}` | All **28 / 28** catalog functions | **[Lean]** (via Stage 7 + Stages 5–6 composition) |

### Honest List of Open Items
1. **Fractional `J^α` in Lean**: Only natural orders `n ∈ ℕ` and the `Γ(n + 1)` bridge are formalized in Lean; the general `α > 0` Riemann–Liouville integral, Beta-function semigroup `J^α J^β = J^{α+β}`, and Mittag-Leffler fixed-point proof remain informal + numerical.
2. **General polynomial `Q(J)` uniqueness in Lean**: Uniqueness is Lean-proved for every monomial `c J^k` (`k ≥ 1`), not yet for a multi-term polynomial `∑_{j=1}^k c_j J^j`.
3. **Full operator-norm Banach algebra formalization**: `neumann_resolvent_residual_tendsto_zero` proves pointwise convergence of `(I - λ J) S_n(λ, g) → g`, not full uniform operator-norm convergence of `(I - λ J)^{-1}` on `C[-R, R]` or compactness of `J`.
4. **Dyson series & `exp(t J)` in Lean**: Both are informal + numerically verified; formalizing matrix-valued Picard/Dyson iteration and the Bessel kernel in Lean is future work.
5. **Minimal set `{J, mul, sub}` without `div`**: `{J, mul, sub}` reaches `exp, sin, cos, sinh, cosh`, whereas `ln, arctan, tan, tanh, sigma, logx` use `div` (or `inv`). Whether `inv` itself can be recovered from `{J, mul, sub}` without `div` (e.g. via `e^{-ln x}` circularly, or an ODE like `y' = -y^2` which is nonlinear!) is not yet analyzed.
