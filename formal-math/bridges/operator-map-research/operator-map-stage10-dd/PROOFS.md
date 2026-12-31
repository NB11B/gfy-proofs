# Stage 10: Lean 4 Formalization of Differential-Dilation (DD) Closure Theory

**Location:** `/workspace/research/operator-map-stage10-dd/`
**Toolchain:** Lean 4.34.1 + Mathlib (`d13f23b723b8a846827a245b89c10fc7d3f11612` via `/workspace/gln-verify/repo`)
**Ring:** `PowerSeries ℚ` (exact rational coefficients throughout; zero decimals)
**Verification status:** All 49 main theorems in `OperatorMapStage10DD.lean` compile cleanly with **0 `sorry`**, **0 `admit`**, and **0 custom axioms**. Every theorem's `#print axioms` output in `AuditStage10DD.lean` (`audit10.out`) lists only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

---

## Files

- `OperatorMapStage10DD.lean` — Operator definitions on `PowerSeries ℚ` and all 49 main theorems across 6 sections.
- `AuditStage10DD.lean` — Imports `OperatorMapStage10DD` and runs `#print axioms` on all 49 main theorems.
- `compile.sh` — Single-file compilation script reusing the prebuilt `/workspace/gln-verify/repo` environment with local `.olean` output in `oleans/`.
- `audit10.out` — Captured output of compiling `AuditStage10DD.lean`.
- `PROOFS.md` — This index.

---

## Operator Definitions (`PowerSeries ℚ`)

All operators match the exact conventions in `/workspace/research/emergence-engine/series_ops.py` (on the `β = 0` formal power series ring `ℚ[[x]]`):

- `S a` (`PowerSeries.rescale a`): `(S_a f)(x) = f(ax)`, coefficientwise `c_n ↦ a^n c_n`.
- `D` (`PowerSeries.derivative`): `(D f)(x) = f'(x)`, coefficientwise `c_n ↦ (n + 1) c_{n+1}`.
- `J`: `(J f)(x) = ∫_0^x f(t) dt`, coefficientwise `c_0 ↦ 0`, `c_n ↦ c_{n-1} / n` for `n ≥ 1`.
- `Mx`: `(M_x f)(x) = x f(x)`.
- `H`: `(H f)(x) = ∫_0^x (f(t) - f(0))/t dt`, coefficientwise `c_0 ↦ 0`, `c_n ↦ c_n / n` for `n ≥ 1`.
- `Jq q`: Jackson `q`-integral, coefficientwise `c_0 ↦ 0`, `c_n ↦ c_{n-1} (1 - q) / (1 - q^n)` for `n ≥ 1`.
- `expSeries ρ`: `e^{ρ x} = ∑_{n ≥ 0} (ρ^n / n!) x^n`.
- `Borel`: Borel transform `B(∑ c_n x^n) = ∑ (c_n / n!) x^n`.
- `rising x n`: Pochhammer symbol `(x)_n = ∏_{k=0}^{n-1} (x + k)`.
- `fracWeight α`: fractional weight `c_n ↦ (n! / (α + 1)_n) c_n` (matching `J^α` for `0 < α < 1` on `β = 0` series).
- `gammaGauge α`: diagonal `Γ`-gauge pullback `U_α : c_n ↦ ((α + 1)_n / n!) c_n`.

---

## Theorem Index

### 1. Commutation Rules & Borel Conjugation (19 theorems)

| Theorem | Plain Math Statement | Source Claim | Status |
|---|---|---|---|
| `D_comp_S` | `D(S_a f) = a · S_a(D f)` | `MATRIX.md`, `DD_CLOSURE.md` §1 | General proof |
| `J_comp_S_mul` | `a · J(S_a f) = S_a(J f)` (all `a ∈ ℚ`) | `MATRIX.md`, `DD_CLOSURE.md` §1 | General proof |
| `J_comp_S` | `J(S_a f) = a⁻¹ · S_a(J f)` (`a ≠ 0`) | `MATRIX.md`, `DD_CLOSURE.md` §1 | General proof |
| `Mx_comp_S_mul` | `a · M_x(S_a f) = S_a(M_x f)` (all `a ∈ ℚ`) | `MATRIX.md`, `DD_CLOSURE.md` §1 | General proof |
| `Mx_comp_S` | `M_x(S_a f) = a⁻¹ · S_a(M_x f)` (`a ≠ 0`) | `MATRIX.md`, `DD_CLOSURE.md` §1 | General proof |
| `D_comp_J` | `D(J f) = f` | `MATRIX.md` | General proof |
| `J_comp_D` | `J(D f) = f - f(0)` | `MATRIX.md`, `DD_UNIFY.md` §A3 | General proof |
| `commutator_D_Mx` | `[D, M_x] f = D(M_x f) - M_x(D f) = f` | `MATRIX.md` | General proof |
| `S_comp_S` | `S_a(S_b f) = S_{ab} f` | `MATRIX.md`, `DD_UNIFY.md` §B2 | General proof |
| `S_expSeries` | `S_a(e^{ρ x}) = e^{a ρ x}` | `DD_CLOSURE.md` §1, `DD_UNIFY.md` §B2 | General proof |
| `D_expSeries` | `D(e^{ρ x}) = ρ · e^{ρ x}` | `DERIVATIVE_CLOSURE.md` | General proof |
| `H_comp_Mx` | `H(M_x f) = J f` | `DD_CLOSURE.md` §1 | General proof |
| `Mx_comp_D_comp_H` | `M_x(D(H f)) = f - f(0)` | `DD_CLOSURE.md` §1 | General proof |
| `I_sub_S_comp_Jq` | `(I - S_q)(J_q f) = (1 - q) M_x f` (for `q^{n+1} ≠ 1`) | `BRIDGE.md`, `series_ops.py`, `DD_UNIFY.md` §A3 | General proof |
| `Borel_S` | `B(S_a f) = S_a(B f)` | `DD_CLOSURE.md` §1 | General proof |
| `Borel_H` | `B(H f) = H(B f)` | `DD_CLOSURE.md` §1 | General proof |
| `Borel_Mx` | `B(M_x f) = J(B f)` | `DD_CLOSURE.md` §1 | General proof |
| `Borel_J` | `B(J f) = H(J(B f))` | `DD_CLOSURE.md` §1 | General proof |
| `Borel_D` | `B(D f) = D(M_x(D(B f)))` | `DD_CLOSURE.md` §1 | General proof |

*Note on `I_sub_S_comp_Jq`:* The `DD_CLOSURE.md` table wrote `(I - a S_a) g = (1 - a) x f`, whereas `series_ops.py` and `DD_UNIFY.md` §A3 use `(I - S_q)(J_q f) = (1 - q) x f`. We proved the exact identity matching `series_ops.py` and `DD_UNIFY.md` §A3.

### 2. General Derivative-Elimination Rule (5 theorems)

| Theorem | Plain Math Statement | Source Claim | Status |
|---|---|---|---|
| `derivative_elimination_const` | If `f = c · S_q f + b` (`c ∈ ℚ`), then `f' = q c · S_q(f') + b'` | `DERIVATIVE_CLOSURE.md` | General proof |
| `derivative_elimination_step` | If `f = a · S_q f + b`, then `a' f = a' b + a(f' - q a S_q(f') - b')` (no invertibility needed) | `DERIVATIVE_CLOSURE.md` | General proof |
| `derivative_elimination_poly` | If `f = a · S_q f + b`, `g = f'`, `R = g - q a S_q g - b'`, then `(a')^2 (g - b') = ((a')^2 - a a'') R + a a' R'` (denominator-cleared polynomial form; no invertibility hypotheses) | `DERIVATIVE_CLOSURE.md` | General proof |
| `derivative_elimination_unit` | If `f = a · S_q f + b` and `u = a'` is a unit in `ℚ[[x]]`, then `g = D(b + a u⁻¹ (g - q a S_q g - b'))` | `DERIVATIVE_CLOSURE.md` | General proof |
| `cantor_derivative_eq` | If `Φ = ((1 + e^{2x/3})/2) S_{1/3} Φ`, `g = Φ'`, `v = e^{2x/3}`, then `12 g + 2(v - 1) S_{1/3} g - 18 g' + (v + 1) S_{1/3} g' = 0` | `DERIVATIVE_CLOSURE.md` (Cantor) | General proof |

### 3. Cantor Moment Recurrence, Uniqueness, Existence & Exact Values (8 theorems)

| Theorem | Plain Math Statement | Source Claim | Status |
|---|---|---|---|
| `cantor_moment_recurrence` | If `Φ = ((1 + e^{2x/3})/2) S_{1/3} Φ`, then for all `n ∈ ℕ`, `(2 · 3^n - 2) μ_n = ∑_{k < n} C(n, k) 2^{n-k} μ_k` where `μ_n = n! [x^n] Φ` | `DD_UNIFY.md` §B2 | General proof |
| `cantor_unique` | `Φ = ((1 + e^{2x/3})/2) S_{1/3} Φ` with `Φ(0) = 1` determines `Φ ∈ ℚ[[x]]` uniquely | `DD_UNIFY.md` §B2 | General proof |
| `cantorEGF_constantCoeff` | The explicitly constructed `cantorEGF` has constant term `1` | `series_ops.py` | General proof |
| `cantorEGF_satisfies_eq` | `cantorEGF = ((1 + e^{2x/3})/2) S_{1/3} cantorEGF` (existence) | `DD_CLOSURE.md` §1 | General proof |
| `cantor_moment_zero` | `μ_0 = 1` | `DD_UNIFY.md` §B2 | General proof |
| `cantor_moment_one` | `μ_1 = 1/2` | `DD_UNIFY.md` §B2 | General proof |
| `cantor_moment_two` | `μ_2 = 3/8` | `DD_UNIFY.md` §B2 | General proof |
| `cantor_moment_three` | `μ_3 = 5/16` | `DD_UNIFY.md` §B2 | General proof |

### 4. Second-Refinement Identity for `g = Fix(Φ_C; J_{1/2})` (4 theorems)

| Theorem | Plain Math Statement | Source Claim | Status |
|---|---|---|---|
| `second_refinement_general` | For any `p, q ∈ ℚ` and `Φ = a · S_q Φ`, with `h = Φ - S_p Φ`, `(a - S_p a)(S_p h - S_{p^2} a · S_{p q} h) = (S_p a - S_{p^2} a)(h - a · S_q h)` | `DD_UNIFY.md` §A3 (generalized) | General proof |
| `fix_Jq_half_h_eq` | If `g = Φ + J_{1/2} g`, then `g - S_{1/2} g - (1/2) x g = Φ - S_{1/2} Φ` | `DD_UNIFY.md` §A3 | General proof |
| `S_quarter_cantorA` | `S_{1/4}(a_C) = (1 + e^{x/6}) / 2` | `DD_UNIFY.md` §A3 | General proof |
| `cantor_fix_Jq_half_second_refinement` | For `Φ = a_C · S_{1/3} Φ` and `g = Φ + J_{1/2} g`, with `h = g - S_{1/2} g - (1/2) x g`, `(a_C - S_{1/2} a_C)(S_{1/2} h - S_{1/4} a_C · S_{1/6} h) = (S_{1/2} a_C - S_{1/4} a_C)(h - a_C · S_{1/3} h)` | `DD_UNIFY.md` §A3 | General proof |

### 5. Gamma-Weighted Recurrence & General `Γ`-Gauge Pullback (2 theorems)

| Theorem | Plain Math Statement | Source Claim | Status |
|---|---|---|---|
| `J12_geom_recurrence` | For `c_n = n! / (3/2)_n = Γ(n+1) Γ(3/2) / Γ(n + 3/2)`, `(2n + 2) c_n = (2n + 3) c_{n+1}` for all `n ∈ ℕ` | `DD_UNIFY.md` §B1 | General proof |
| `gammaGauge_comp_fracWeight` | For any `α > -1`, `U_α(W_α f) = f` | `DD_CLOSURE.md` §1 | General proof |

### 6. General First-Order DD Closure Lemmas (11 theorems)

All closure lemmas below are proved for any first-order equation `f = a · S_q f + b` in `PowerSeries ℚ` (arbitrary `a, b ∈ ℚ[[x]]`, `q ∈ ℚ`):

| Theorem | Plain Math Statement | Source Claim | Status |
|---|---|---|---|
| `dd_closure_J` | If `g = J f`, then `D g = a · S_q(D g) + b` | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_J_Dfirst` | If `g = J f`, then `q · D g = a · D(S_q g) + q · b` | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_J2` | If `g = J(J f)`, then `D^2 g = a · S_q(D^2 g) + b` | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_Mx` | If `g = M_x f`, then `q · g = a · S_q g + q · M_x b` | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_S` | If `g = S_c f` (any `c ∈ ℚ`, even incommensurate with `q`), then `g = (S_c a) · S_q g + S_c b` | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_H` | If `f(0) = 0` and `g = H f`, then `M_x(D g) = a · S_q(M_x(D g)) + b` | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_Fix_Mx` | If `g = f + M_x g`, then `(1 - x) g = a(1 - q x) S_q g + b` | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_Jp_twobase` | If `g = J_p f` (`p^{n+1} ≠ 1`), then `q(g - S_p g) = a(S_q g - S_{q p} g) + q(1 - p) M_x b` (two-base `{q, p}`) | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_Jq_single` | Specialization `p = q`: `q(g - S_q g) = a(S_q g - S_{q^2} g) + q(1 - q) M_x b` (single-base `DD(q, K)`) | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_mul_homog` | If `f_1 = a_1 S_q f_1` and `f_2 = a_2 S_q f_2`, then `f_1 f_2 = (a_1 a_2) S_q(f_1 f_2)` | `DD_CLOSURE.md` §1 | General proof |
| `dd_closure_Fix_J` | If `g = f + J g`, then `h = D g - g` satisfies the 2nd-order derivative-elimination equation `(a')^2 (h - b') = ((a')^2 - a a'') R + a a' R'` | `DD_CLOSURE.md` §1 | General proof |

---

## Claims Not Formalized (and Why)

1. **Higher-order general `DD(q, K)` closure for arbitrary `(r, s)` (sums via Ore LCLM, general-order `r ≥ 1` products, `Fix(·; J^2)`, and general `Fix(·; J_q)`):**
   Proving closure for arbitrary `(r, s)` requires formalizing left Ore domains / skew-polynomial elimination in `K⟨D, S_q⟩` (noncommutative Noetherian / finite-rank module arguments). We formalized the full first-order `(r = 0, s = 1)` closure table instead (11 general theorems + derivative elimination + second-refinement identity).
2. **Takagi EGF functional equation & Takagi derivative equation (`DERIVATIVE_CLOSURE.md`):**
   The Takagi EGF seed equation `x^2 Φ_T(x) - (x^2 / 4)(1 + e^{x/2}) Φ_T(x/2) = (1 - e^{x/2})^2` has `a(x) = (1 + e^{x/2}) / 4` and nonzero forcing `b(x) = (1 - e^{x/2})^2 / x^2`. The general rule `derivative_elimination_poly` applies directly to it, but we did not separately expand the Takagi-specific `x^4` polynomial identity or define `takagiEGF`.
3. **Non-existence of finite-order `n`-recurrences over `R_coeff` for `cantor_egf` (`DD_UNIFY.md` §B1):**
   `DD_UNIFY.md` §B1 checked bounded orders `R ≤ 6` and bidegree `(4, 4)` via exact linear algebra; a general impossibility proof for all orders `R` would require transcendental/asymptotic analysis of the Cantor moments. We formalized the positive side instead: the exact full-history binomial convolution recurrence `cantor_moment_recurrence` that explains why `e^{2x/3}` couples all earlier moments.
4. **Bounded coefficient checks of witness equations from `dd_results.jsonl` (Priority 7, optional):**
   Omitted because Priorities 1–6 were all completed as general theorems.
5. **Weakening notes (honesty check):**
   - `derivative_elimination_poly` is the denominator-cleared polynomial form (holds for *all* `a, b, f ∈ ℚ[[x]]`, with zero invertibility hypotheses); the exact quotient-rule form is also proved as `derivative_elimination_unit` under the hypothesis that `D a` is a unit in `ℚ[[x]]`.
   - `J12_geom_recurrence` uses the exact rational Pochhammer normalization `c_n = n! / (3/2)_n` (which equals `Γ(n+1) Γ(3/2) / Γ(n+3/2)` and matches `series_ops.py`'s `op_J12`) rather than real `Real.Gamma`, keeping the entire formalization in exact `ℚ`.
   - `dd_closure_H` assumes `constantCoeff f = 0`, matching `series_ops.py`'s domain for `op_H` on `β = 0` series.
