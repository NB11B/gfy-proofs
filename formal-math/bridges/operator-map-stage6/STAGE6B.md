# Stage 6b — Closing Remaining Gaps (m = 2 Obstructions, Explicit Coupled Systems, Rational-Start m = 1)

Directory: `/workspace/research/operator-map-stage6/` (read-only over earlier directories).
All new constructions and theorems are in `OperatorMapStage6b.lean` and audited in `AuditStage6b.lean` (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## 1. Priority 1 — Two Variables (`m = 2`) for `exp` (and `ln, sin, cos, arctan`)

### Numerical Search (Informal)
We tested 1,125 autonomous 2-variable rational systems across counter-driven Riccati recurrences `a' = (a*(b^2 + c1*x*b + c2*x^2) + c3*x) / (c5*x*a + b^2 + c6*x*b + c7*x^2)`, halving/doubling/coth-duplication maps (`b' = b/2`, `2b`, `(b+1/b)/2`, `2b/(1+b^2)`, `2b^2-1`), and rational Lehmer mean compounds (`(A, C)`, `(H, C)`, `(A, L_{-1})`, `(A, L_3)`, `(H, L_3)`) targeting `exp, ln, sin, cos, arctan`. None matched any of the five targets. The recovered probe is saved as `recovered_probe.ts` and its rerun output as `probe_output.txt`. The rerun printed `Tested 1125 candidate systems.` and no `HIT!` line. The count covers only the Riccati and halving/doubling loops; the five Lehmer-mean compounds in the first cell are printed separately and are not included in the 1,125. The test is numerical (five sample points per target, tolerance 1e-4, finite-value checks), so "none matched" is not a proof.

Informal structural note: doubling maps (`u ↦ 2u`) for `exp, tanh, tan` and the logarithmic mean `(b-a)/ln(b/a)` are rational, whereas the contracting halving maps (`u ↦ u/2`) that converge to a limit require square roots (e.g. Borchardt's algorithm).

### Proved `m = 2` Impossibility Classes (Lean)
All theorems below are proved in `OperatorMapStage6b.lean` (building on `OperatorMapStage6.coupled2_convergent_fixed_point` and `coupled2_counter_leading_obstruction`):

1. **Additive counter-driven with `x`-independent denominator** (`coupled2_additive_xfree_den_is_poly`, `coupled2_additive_xfree_den_algebraic`):
   Any system `(a', b') = (a + (∑_{j < D} p_j(b) x^j) / Q(b), b + 1)` with rational start `a0(x) = N0(x) / D0(x)` converging pointwise on a non-empty open interval `(u, v)` has a rational (hence algebraic) limit `F(x) = a0(x) + ∑_{j < D} c_j x^j` on `(u, v)` (proved without assuming separate convergence of each coefficient series). Hence it cannot reach `exp, ln, sin, cos, arctan, arcsin, arccos`.
2. **Additive counter-driven with general `(b, x)`-dependent update** (`coupled2_additive_poly_denom_cannot_reach_exp`):
   Any system `(a', b') = (a + stepAdd(b, x), b + 1)` on `[0, ∞)` with `|a0(x)| ≤ C0 (1 + x)^{D0}` and `|stepAdd(k + 1, x)| ≤ C (1 + x)^D / (k + 1)^2` for all `k ∈ ℕ, x ≥ 0` has a polynomially-bounded limit on `[0, ∞)`, hence cannot reach `Real.exp`.
3. **Multiplicative counter-driven with odd `x`-degree numerator** (`coupled2_mult_odd_deg_cannot_reach_exp`):
   Any system `(a', b') = (a * (N(b, x) / Q(b, x)), b + 1)` converging to `Real.exp` on all `ℝ` cannot have `x ↦ N(k, x)` of odd degree for any `k ≥ 1` (proved via IVT: `exists_real_root_of_odd_natDegree`).
4. **Multiplicative counter-driven with uniform `O(1/k^2)` perturbation** (`coupled2_mult_unif_bound_cannot_reach_exp`):
   Any system `(a', b') = (a * (1 + R(b, x)), b + 1)` on `[0, ∞)` with polynomially-bounded start and `|R(k + 1, x)| ≤ C / (k + 1)^2` uniformly in `x ≥ 0` has a polynomially-bounded limit, hence cannot reach `Real.exp`.
5. **Halving second coordinate `b' = b / 2`** (`coupled2_halving_leading_obstruction`):
   Any system `(a', b') = (P(x, a, b) / Q(x, a, b), b / 2)` with continuous `P, Q` converging to `F(x)` satisfies `F(x) * Q(x, F(x), 0) = P(x, F(x), 0)`; hence unless `P(x, a, 0) ≡ a * Q(x, a, 0)` identically, `F(x)` is algebraic.

### What Remains Open for `m = 2`
A global impossibility proof for `m = 2` reaching `exp, ln, sin, cos, arctan` remains open in the following unblocked regimes:
- Convergent 2-variable rational systems with a **degenerate curve of fixed points** (rational analogs of AGM / Borchardt).
- Counter-driven systems with `a' = a + O(1/b)` outside the classes above — specifically: (i) **non-abelian Riccati** recurrences `a' = (α a + β)/(γ a + δ)`, (ii) **multiplicative** systems `a' = a * (N(k, x) / Q(k, x))` whose numerators have even `x`-degree and nowhere vanish on `ℝ` (and whose `x`-growth is not uniformly `O(1/k^2)`), (iii) **additive** systems where `|P(k, x) / Q(k, x)|` is not bounded by `C(1 + x)^D / k^2` on `[0, ∞)`.
- Non-counter diverging/oscillating `b'` maps (e.g. `b' = 2b`, alternating sign, or coupled diverging `b`).

## 2. Priority 2 — Explicit Coupled Systems & Recomputed Generating Set

We added explicit autonomous `m = 3` coupled rational systems (no external counter) in `OperatorMapStage6b.lean`:
- `coupled3_artanh_strict` & `coupled3_artanh_tendsto` (exact domain `(-1, 1)`)
- `coupled3_sinh_strict` (all `ℝ`)
- `coupled3_cosh_strict` (all `ℝ`)

Combined with `RecheckStage5.coupled3_{exp,cos,sin}_strict`, `OperatorMapStage6.coupled3_arctan_no_zero_strict`, `OperatorMapStage6.hypot_m1_strict`, Stage 4's `m = 1` Heron/fixed-point systems, and Stage 2/3/5/6 strict compositions — **excluding ALL external-counter series theorems** and charging every operator including `A0 = 0` constructors (`analyze_stage6b_explicit_coupled.py` → `stage6b_explicit_coupled_generating_sets.json`):

- **`proved_strict`**: minimum generating set size is **still 3**, zero-in-degree `[]`.
  - **`{div, mul, sub}` STILL reaches 28/28 strictly** (as do `{inv, mul, sub}`, `{exp, logx, mul}`, `{exp, logx, pow}`).
  - Note: `{add, div, mul}` reaches **10/28** strictly (it includes `arctan` via `coupled3_arctan_no_zero_strict`, but drops `exp` because `RecheckStage5.coupled3_exp_strict` starts at `A0 = 0` rather than `A0 = 1`).
- **`proved_all_equiv`**: minimum generating set size is **still 2** (`{div, sub}`, `{mul, sub}`, `{exp, logx}`).

### Rational-Start `m = 1` Impossibility for Inverse Trig
Proved in `OperatorMapStage6b.lean`:
- `familyA_ratStart_cannot_reach_arctan`
- `familyA_ratStart_cannot_reach_arcsin`
- `familyA_ratStart_cannot_reach_arccos`

## 3. Optional Item (Euler Product = `sin(π x) / (π x)`)
Skipped as instructed ("only if cheap"): Mathlib 4.34 does not expose a ready-made `tendsto_euler_sin_prod` lemma, so proving the identity from scratch was left out to stay within budget.
