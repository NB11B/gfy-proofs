# Core-Lean Concrete Link v2 (`lean-concrete-link-v2`)

**Toolchain:** Pure Lean 4.34.1 core (`~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean`) — **zero Mathlib, zero Std/Batteries, zero `lake` builds**.
**Directory:** `/workspace/research/lean-concrete-link-v2/` (v1 at `/workspace/research/lean-concrete-link/` left untouched).
**Status:** `run_all.sh` exits **0** on a clean rebuild (all `.olean` removed first). All **9** modules and **49** audited declarations compile cleanly with **0 `sorry`**, **0 `Classical.choice`**, and **0 custom axioms** `[proved]`.

---

## 1. Axiom Audit: Before (v1) vs After (v2) `[proved]`

### Before (v1 — `/workspace/research/lean-concrete-link/`)
- `CoreConcrete.Q.instCoreField`: `[propext, Quot.sound]`
- **18 declarations depended on `[propext, Classical.choice, Quot.sound]`**:
  1. `CoreConcrete.SkewPoly.toLeftOreAlgebra`
  2. `CoreConcrete.SkewPoly.toOreAction`
  3. `CoreConcrete.constOpLeftOre`
  4. `CoreConcrete.constDiffFpsAction`
  5. `CoreConcrete.diffOpLeftOre`
  6. `CoreConcrete.diffOpRatFuncAction`
  7. `CoreConcrete.dilOpLeftOre`
  8. `CoreConcrete.dilOpRatFuncAction`
  9. `CoreConcrete.mahlerOpLeftOre`
  10. `CoreConcrete.mahlerOpRatFuncAction`
  11. `CoreConcrete.Seeds.L_exp_annihilates_expFPS`
  12. `CoreConcrete.Seeds.D1_exp_all_words_hom`
  13. `CoreConcrete.Seeds.D1_exp_concrete_word_INT_DIFF`
  14. `CoreConcrete.Seeds.cantor_egf_all_words_hom`
  15. `CoreConcrete.Seeds.takagi_egf_all_words_tracked`
  16. `CoreConcrete.Seeds.B1_all_words_hom`
  17. `CoreConcrete.Seeds.D2_bessel_all_words_hom`
  18. `CoreConcrete.Seeds.M1_y_E4_quarter_all_words_hom`

**Root causes of `Classical.choice` in v1:**
1. `by_cases` in `SkewPoly.lean` (expanded to `Classical.em`).
2. `omega` calls in `SkewPoly.lean`.
3. Four `simp at ...` calls in `SkewList.mul_spec` and `SkewList.length_sub_lt_of_same_lead` that triggered Lean 4.34.1 `Init`'s `Nat.right_eq_add` / `Nat.add_eq_right` simp lemmas (which invoke `Classical.propDecidable`).

**Fixes applied in v2:**
- Replaced every `by_cases` with decidable case splits (`if h : ... then ... else ...` / `Decidable.byCases`) using explicit `DecidableEq` instances on `CoreRing` / `LeftOreDomain`.
- Replaced `omega` with elementary `Nat` arithmetic lemmas.
- Replaced those four `simp` calls with explicit `Nat` cancellation rewrites.

### After (v2 — `/workspace/research/lean-concrete-link-v2/`)
**Every one of the 49 audited declarations (all 19 original v1 declarations + 30 new v2 declarations) depends ONLY on `[propext, Quot.sound]` — ZERO `Classical.choice`, ZERO `sorryAx`, ZERO custom axioms** `[proved]`:

**Part A — Original 19 declarations (all now `[propext, Quot.sound]`, down from 18 with `Classical.choice`):**
- `CoreConcrete.Q.instCoreField`
- `CoreConcrete.SkewPoly.toLeftOreAlgebra`
- `CoreConcrete.SkewPoly.toOreAction`
- `CoreConcrete.constOpLeftOre`
- `CoreConcrete.constDiffFpsAction`
- `CoreConcrete.diffOpLeftOre`
- `CoreConcrete.diffOpRatFuncAction`
- `CoreConcrete.dilOpLeftOre`
- `CoreConcrete.dilOpRatFuncAction`
- `CoreConcrete.mahlerOpLeftOre`
- `CoreConcrete.mahlerOpRatFuncAction`
- `CoreConcrete.Seeds.L_exp_annihilates_expFPS`
- `CoreConcrete.Seeds.D1_exp_all_words_hom`
- `CoreConcrete.Seeds.D1_exp_concrete_word_INT_DIFF`
- `CoreConcrete.Seeds.cantor_egf_all_words_hom`
- `CoreConcrete.Seeds.takagi_egf_all_words_tracked`
- `CoreConcrete.Seeds.B1_all_words_hom`
- `CoreConcrete.Seeds.D2_bessel_all_words_hom`
- `CoreConcrete.Seeds.M1_y_E4_quarter_all_words_hom`

**Part B — General `LeftOreDomain` & Multi-Generator Coupled Algebras `K⟨D, S₁, …, S_k⟩` (all `[propext, Quot.sound]`):**
- `CoreConcrete.SkewPoly.instLeftOreDomain`
- `CoreConcrete.DiffOpLift.liftToDiffOp`
- `CoreConcrete.MultiOre.instLeftOreDomain`
- `CoreConcrete.MultiOre.toLeftOreAlgebra`
- `CoreConcrete.CoreDDModuleCtx.toOreAction`
- `CoreConcrete.CoreDDModuleCtx.toOreAction_eval_zero`

**Part C — Concrete Coupled Instances & Coupled Seeds (all `[propext, Quot.sound]`):**
- `CoreConcrete.multiConstDilLeftOre`
- `CoreConcrete.multiConstDilFpsAction`
- `CoreConcrete.ratFuncDilLeftOre`
- `CoreConcrete.ratFuncDilAction`
- `CoreConcrete.ratFuncMahler1LeftOre`
- `CoreConcrete.ratFuncMahler1Action`
- `CoreConcrete.CoupledSeeds.L_A3_ne_zero`
- `CoreConcrete.CoupledSeeds.L_A3_eval_expFPS_zero`
- `CoreConcrete.CoupledSeeds.A3_weierstrass_fps_all_words_hom`
- `CoreConcrete.CoupledSeeds.L_A3_rat_ne_zero`
- `CoreConcrete.CoupledSeeds.A3_weierstrass_ratFunc_all_words_hom`
- `CoreConcrete.CoupledSeeds.L_E1a_ne_zero`
- `CoreConcrete.CoupledSeeds.smooth23FPS_ne_zero`
- `CoreConcrete.CoupledSeeds.L_E1a_annihilates_smooth23FPS`
- `CoreConcrete.CoupledSeeds.E1a_smooth_2_3_fps_all_words_hom`
- `CoreConcrete.CoupledSeeds.L_mahler2_D_ne_zero`
- `CoreConcrete.CoupledSeeds.mahler2_D_ratFunc_all_words_hom`

**Part D — Formal Laurent Series `Q((x))` Action for `Q(x)⟨D⟩` (all `[propext, Quot.sound]`):**
- `CoreConcrete.LaurentQ.mulPoly_injective`
- `CoreConcrete.LaurentQ.mulPoly_divPoly`
- `CoreConcrete.diffOpLaurentAction`
- `CoreConcrete.LaurentSeeds.expDivX_pole`
- `CoreConcrete.LaurentSeeds.L_expDivX_ne_zero`
- `CoreConcrete.LaurentSeeds.L_expDivX_annihilates_expDivX`
- `CoreConcrete.LaurentSeeds.expDivX_laurent_all_words_hom`

### Why `propext` and `Quot.sound` remain
- `Quot.sound`: `Q`, `RatFunc Q`, and `LaurentQ` are constructed as `Quot` types (equivalence classes of integer pairs, polynomial fractions, and valuation-shifted coefficient sequences).
- `propext`: Used by `funext` (which Lean defines via `Quot.sound` + `propext`) for function extensionality on `FPS` (`Nat → Q`) and `LaurentQ` coefficient sequences, and by equality of subtypes/records containing `Prop` proofs (such as `SkewPoly` canonical-form proofs and `LeftOreDomain` witness subtypes).
- Neither `propext` nor `Quot.sound` introduces non-constructive choice; every witness (Euclidean/pseudo-division, left Ore common multiple, Laurent polynomial division) is computed by total structural/fuel recursion.

---

## 2. What Was Ported and Proved `[proved]`

### A. Constructive `LeftOreDomain` and Left Pseudo-Division (`CoreAlgebra.lean`, `SkewPoly.lean`)
Instead of constructing a skew field of fractions `Frac(K⟨D⟩)` (which would require another quotient layer), we generalized `SkewPoly D σ δ` directly from `[CoreDivRing D]` to any constructive `[LeftOreDomain D]`:
- `class LeftOreDomain (D : Type u) extends CoreRing D` with `zero_ne_one`, `mul_ne_zero`, `decEq`, and constructive `leftOre : ∀ {a b : D}, a ≠ 0 → b ≠ 0 → { qr : D × D // qr.1 ≠ 0 ∧ mul qr.1 a = mul qr.2 b }`.
- Automatic `instance [CoreDivRing D] : LeftOreDomain D`.
- Constructive **left pseudo-division** in `SkewPoly D σ δ`: given `P, Q` with `Q ≠ 0`, produces `c ∈ D \ {0}`, `q, r : SkewPoly D σ δ` such that `c · P = q · Q + r` and `deg(r) < deg(Q)` (or `r = 0`).
- Iterating left pseudo-division yields a constructive Euclidean/Ore descent and **`instance [LeftOreDomain D] (σ : InjRingEndo D) (δ : SkewDeriv D σ) : LeftOreDomain (SkewPoly D σ δ)`** — allowing **arbitrary iterated Ore extensions** `D[T₁;σ₁,δ₁][T₂;σ₂,δ₂]⋯[T_k;σ_k,δ_k]` with zero extra quotients and zero `Classical.choice`.

### B. Multi-Generator Coupled Algebras `K⟨D, S₁, …, S_k⟩` (`MultiGenOre.lean`, `RatFunc.lean`, `CoupledInstances.lean`)
Core-Lean port of `NonConstOre.lean` (`NonConstDDFieldCtx` / `NonConstDDModuleCtx`) without Mathlib:
1. **Differential operator lift (`DiffOpLift.liftToDiffOp`):** Given a field `K`, derivation `δ`, injective endomorphism `σ : K → K`, and nonzero twist `u ∈ Kˣ` satisfying the twisted chain rule `δ(σ a) = u · σ(δ a)`, lifts `σ` to an injective ring endomorphism of `K⟨D⟩ = SkewPoly K id δ` sending `a ↦ σ a` and `D ↦ u⁻¹ · D`. Also proves `liftToDiffOp_comm` when two twisted endomorphisms commute on `K` with compatible twists (`σ₁(u₂) · u₁ = σ₂(u₁) · u₂`).
2. **Iterated shift Ore extension (`MultiOre ctx`):** For any `CoreDDFieldCtx K k` (arbitrary `k : Nat` commuting twisted endomorphisms `σ_i` with nonzero twists `u_i ∈ Kˣ`), constructs `MultiOre ctx = K⟨D, S₁, …, S_k⟩` by iterating `SkewPoly R σ_i 0`, proves `MultiOre.instLeftOreDomain`, and instantiates `MultiOre.toLeftOreAlgebra : CorePushforward.LeftOreAlgebra (MultiOre ctx)`.
3. **Coupled module action (`CoreDDModuleCtx.toOreAction`):** Given a `K`-module `M` with `D_M` and shift operators `S_i : M → M` satisfying `D_M(S_i f) = u_i · S_i(D_M f)` and `S_i(S_j f) = S_j(S_i f)`, constructs `CorePushforward.OreAction (MultiOre.toLeftOreAlgebra ctx) M` and proves `toOreAction_eval_zero`.
4. **Concrete coupled algebras instantiated:**
   - `multiConstDilLeftOre` / `multiConstDilFpsAction`: `Q⟨D, S_{c₁}, …, S_{c_k}⟩` acting on `FPS` for any `k` nonzero rational scales `c_i ∈ Qˣ`.
   - `ratFuncDilLeftOre` / `ratFuncDilAction`: `Q(x)⟨D, S_{c₁}, …, S_{c_k}⟩` acting on `Q(x)` for any `k` nonzero rational scales `c_i ∈ Qˣ` (using proved chain rule `RatFunc.deriv_substScale` and commutativity `RatFunc.substScale_comm`).
   - `ratFuncMahler1LeftOre` / `ratFuncMahler1Action`: non-constant-twist `Q(x)⟨D, S_m⟩` (with `S_m f(x) = f(x^m)` and non-constant twist `u = m · x^{m-1} ∈ Q(x)ˣ`, using proved chain rule `RatFunc.deriv_substPow`) acting on `Q(x)`.

### C. Genuinely Coupled Seeds (Both `D` and `S_r`) `[proved]`
Taken from `/workspace/research/cgmp-proofs/seeds.c`:
1. **`A3_weierstrass_ps_analog` in `Q⟨D, S_{1/2}⟩` on `FPS`:**
   - Operator `L_A3 = (D² + 1) - ((1/8) D² + 1/2) S_{1/2}`.
   - `L_A3_ne_zero : L_A3 ≠ 0`.
   - `L_A3_eval_expFPS_zero : eval L_A3 expFPS 0 = 47/32` (nontriviality witness: action is nonzero and evaluates exact rational `47/32`).
   - `A3_weierstrass_fps_all_words_hom`: for every `f : FPS` annihilated by `L_A3` and every pushforward word `w : List (CorePushforward.Gen ...)`, there exists a nonzero `L' ∈ Q⟨D, S_{1/2}⟩` annihilating `evalWord w f`.
2. **`A3_weierstrass_ps_analog` in `Q(x)⟨D, S_{1/2}⟩` on `Q(x)`:**
   - `L_A3_rat_ne_zero : L_A3_rat ≠ 0`, `A3_weierstrass_ratFunc_all_words_hom`.
3. **`E1a_smooth_2_3` in 3-generator `Q⟨D, S_{1/2}, S_{1/3}⟩` on `FPS` (simultaneous `D`, `S_{1/2}`, `S_{1/3}`):**
   - Operator `L_E1a = (D - 1)(1 - (1/4) S_{1/2})(1 - (1/9) S_{1/3})` (genuine 3-generator operator with `k = 2` shifts plus `D`).
   - `L_E1a_ne_zero : L_E1a ≠ 0`.
   - Concrete nonzero formal power series solution `smooth23FPS : FPS` (`smooth23FPS 2 = 1 ≠ 0`, proved in `smooth23FPS_ne_zero`) — specifically `x²/2!` (or monomial `c · x²` annihilated by `1 - (1/4) S_{1/2}`, hence by `L_E1a`).
   - `L_E1a_annihilates_smooth23FPS : eval L_E1a smooth23FPS = 0`.
   - `E1a_smooth_2_3_fps_all_words_hom`: all-words pushforward theorem for `smooth23FPS` (both operator and solution are explicitly proved nonzero!).
4. **Non-constant-twist coupled Mahler + `D` seed in `Q(x)⟨D, S_2⟩` on `Q(x)`:**
   - Operator `L_mahler2_D = D · S_2 - 1` (twist `u = 2x ∈ Q(x)ˣ`).
   - `L_mahler2_D_ne_zero : L_mahler2_D ≠ 0`, `mahler2_D_ratFunc_all_words_hom`.

### D. Formal Laurent Series `Q((x))` Action for `Q(x)⟨D⟩` (`LaurentSeries.lean`) `[proved]`
- Defines `LaurentQ := Quot LaurentRel` (pairs `(v : Int, c : Nat → Q)` modulo valuation-shift equivalence `∀ k, coeffAt r₁ k = coeffAt r₂ k`).
- Constructive polynomial multiplication `mulPoly : Poly Q → LaurentQ → LaurentQ`, injectivity `mulPoly_injective` (for `q ≠ 0`), and **constructive polynomial division `divPoly`** (factoring `q = x^m · (c₀ + x · r)` with `c₀ ≠ 0` and inverting the unit via fuel-based recursion, zero `Classical.choice`), proving `mulPoly_divPoly : mulPoly q (divPoly q hq f) = f`.
- Defines `RatFunc Q` scalar action `smulRF`, formal termwise derivative `deriv` (`(deriv f).coeffAt k = (k + 1) · f.coeffAt (k + 1)`), product rule `deriv_smulRF`, and **`diffOpLaurentAction : CorePushforward.OreAction diffOpLeftOre LaurentQ`**.
- **Meromorphic seed with a genuine simple pole:** `expDivX = exp(x) / x ∈ Q((x))`:
  - `expDivX_pole : expDivX.coeffAt (-1) = 1` (strictly outside `FPS`!).
  - `L_expDivX = x · D + (1 - x) ∈ Q(x)⟨D⟩`, `L_expDivX_ne_zero : L_expDivX ≠ 0`.
  - `L_expDivX_annihilates_expDivX : diffOpLaurentAction.act L_expDivX expDivX = 0`.
  - `expDivX_laurent_all_words_hom`: for every pushforward word `w`, there exists nonzero `L' ∈ Q(x)⟨D⟩` annihilating `evalWord w expDivX`.

---

## 3. Nontriviality Audit `[proved]`

Every main theorem was checked so its conclusion cannot be satisfied by a trivial witness (such as `L = 0`, `0 = 0`, or a zero-action module):
- All pushforward theorems conclude `∃ L' : Alg, L' ≠ 0 ∧ act L' (evalWord w f) = 0` (the `L' ≠ 0` requirement is baked into `CorePushforward.pushforward_all_words_hom` and `pushforward_all_words_tracked`).
- Every concrete operator (`L_exp`, `L_A3`, `L_A3_rat`, `L_E1a`, `L_mahler2_D`, `L_expDivX`) has an explicit `≠ 0` proof.
- Concrete nonzero action / nonzero solution witnesses are proved directly in Lean:
  - `L_A3_eval_expFPS_zero : eval L_A3 expFPS 0 = 47/32` (proves `multiConstDilFpsAction` is not the zero action).
  - `smooth23FPS_ne_zero : smooth23FPS ≠ 0` and `L_E1a_annihilates_smooth23FPS` (proves `E1a_smooth_2_3_fps_all_words_hom` applies to a genuine nonzero formal power series).
  - `expDivX_pole : expDivX.coeffAt (-1) = 1` and `L_expDivX_annihilates_expDivX` (proves `expDivX_laurent_all_words_hom` applies to a genuine meromorphic Laurent series with a pole at `x = 0`).
- Negative test of `run_all.sh`: injecting `theorem _test_choice_regression (P : Prop) : P ∨ ¬ P := Classical.em P` into a temporary copy of `AuditConcrete.lean` caused `run_all.sh` to fail with exit code **1** (`FAIL: forbidden axiom 'Classical.choice'`).

---

## 4. What Remains `[paper]`

1. **Analytic / Banach-space function actions** (e.g., holomorphic germs on disks, `L²` / Sobolev spaces, convergence radii): currently formalized on algebraic/formal spaces (`Q(x)`, `FPS = Q[[x]]`, `LaurentQ = Q((x))`) `[paper]`.
2. **Transcendental / exponential coefficient fields** such as `Q(x, e^{r x})` with additive shifts `x ↦ x + r`: our `MultiOre` framework is polymorphic over any `CoreField K` and `CoreDDFieldCtx K k`, so instantiating `Q(x, e^{rx})` only requires constructing that concrete field in core Lean, which is not yet built `[paper]`.
3. **Simultaneous multi-Mahler `Q(x)⟨D, S_{m₁}, S_{m₂}⟩` (`k ≥ 2` Mahler maps):** `ratFuncMahler1LeftOre` proves `Q(x)⟨D, S_m⟩` for any single Mahler map `m ≥ 1` coupled with `D`; for `k ≥ 2` Mahler maps `S_{m₁}, S_{m₂}` the twist compatibility `σ₁(u₂) u₁ = σ₂(u₁) u₂` holds (`m₂ (x^{m₁})^{m₂-1} · m₁ x^{m₁-1} = m₁ m₂ x^{m₁ m₂ - 1}`), and is ready to plug into `CoreDDFieldCtx` once the `RatFunc` power-composition lemma `substPow m₁ (substPow m₂ f) = substPow (m₁ * m₂) f` is added `[paper]`.
4. **Quotient-free rational arithmetic:** `propext` and `Quot.sound` remain because `Q`, `RatFunc Q`, and `LaurentQ` use `Quot`; eliminating even `Quot.sound` would require canonical reduced-fraction representatives everywhere (not needed for constructivity since `Classical.choice` is already 0) `[paper]`.

---
## Review note (Grok Bot, 2027-01-01 7:20 PM ET)
I ran run_all.sh myself from clean, and it exits 0. All 49 audited declarations print exactly [propext, Quot.sound], with no Classical.choice and no sorryAx. The coupled-seed theorems have real content: each is stated for a concrete seed (for example smooth23FPS) in a concrete module, and the nonzero conditions come with proofs.
