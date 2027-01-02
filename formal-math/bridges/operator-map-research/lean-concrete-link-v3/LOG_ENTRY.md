# Research Log Entry — Core-Lean Concrete Link v3

**Date:** 2027-01-01
**Directory:** `/workspace/research/lean-concrete-link-v3/` (copied from `lean-concrete-link-v2`; v2 left untouched)
**Toolchain:** Pure core Lean 4.34.1 (zero Mathlib, zero Std/Batteries, zero `lake`, zero `Classical.choice`)

## Summary of Results

1. **Concrete exponential coefficient field `Q(c)(x)(E)` with additive shift `S_h` (`ExpRatField.lean`) `[proved]`:**
   - Built as a 3-stage `RatFunc` tower: `ConstField = Q(c)` (`c = RatFunc.var` modeling the transcendental constant `e^{rh}`, isomorphic to `Q(e^{rh})` for `rh ∈ Q^×` by Lindemann–Weierstrass `[literature]`), `BaseXField = Q(c)(x)` with `d/dx` and additive shift `x ↦ x + h`, and `ExpField = Q(c)(x)(E)` with `D(x)=1, D(E)=rE` and `S_h(x)=x+h, S_h(E)=cE`.
   - Proved `CoreDDFieldCtx ExpField 1` (`D ∘ S_h = 1 · S_h ∘ D`), instantiated `MultiOre` (`LeftOreAlgebra`) and `CoreDDModuleCtx` / `OreAction` on `ExpField`.
   - Proved all-words homogeneous pushforward theorems with explicit nonzero annihilated witnesses and nontriviality witnesses (`L(1) ≠ 0`) for two genuinely coupled additive-shift seeds:
     - `L_fermi = (1 + c E) S_1 + (1 + E) D - 1` annihilating `1/(1 + E) ≠ 0`.
     - `L_xexp = (x + 1) S_1 + c x D - c (2x - 1)` annihilating `E/x ≠ 0`.

2. **Multi-generator Mahler Ore algebras `Q(x)⟨D, S_{m₁}, …, S_{m_k}⟩` (`MultiMahler.lean`) `[proved]`:**
   - Proved `Poly.substPow_comp`, `RatFunc.substPow_comm`, and non-constant twist commutation `u_{m₁} · σ_{m₁}(u_{m₂}) = u_{m₂} · σ_{m₂}(u_{m₁})` for arbitrary `k` Mahler shifts `m_r ≥ 1`.
   - Specialized to `Q(x)⟨D, S_2, S_3⟩` with the coupled three-generator seed `L_{2,3} = (1 + x + x^2) S_3 + (1 + x) S_2 + (1 - x) D - 3`, proved `L_{2,3}(1/(1-x)) = 0`, `L_{2,3}(1) ≠ 0`, and the all-words pushforward theorem.

3. **Convergent power series with rational radius bounds (`ConvergentFPS.lean`) `[proved]`:**
   - Built choice-free order/absolute value on `Q`, defined `ConvFPS := { f : FPS // ∃ M R ≥ 0, ∀ n, |f n| ≤ M·R^n }`, proved closure under `+, smul, D, S_c`, instantiated `OreAction` of `Q⟨D, S_{c₁}, …, S_{c_k}⟩` on `ConvFPS`, and proved `expFPS` and geometric series belong to `ConvFPS`.

4. **Choice-free gate & verification `[proved]`:**
   - Clean rebuild of `run_all.sh` exits **0**: **12/12 modules**, **90/90 audited declarations**, all depending ONLY on `[propext, Quot.sound]`.
   - Injected `Classical.em` negative test exits **1** (`FAIL: forbidden axiom 'Classical.choice'`).

## Remaining `[paper]` Items
- Full analytic function spaces in core Lean (constructive `R/C`, pointwise evaluation and complex differentiation, contour integration, analytic continuation / identity theorem).
- Combining `ConvFPS` with `LaurentSeries` for germs of meromorphic functions with rational-function coefficients `Q(x)⟨D, S_c⟩`.
- Multi-shift exponential fields with simultaneous algebraic relations among distinct constants `e^{r_i h_j}`.
