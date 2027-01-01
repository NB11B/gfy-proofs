# Concrete Core-Lean Instantiations of `CorePushforward`

**Date:** 2027-01-01 (ET)  
**Toolchain:** Lean 4.34.1 core (`~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean`)  
**Dependencies:** Pure Lean 4 core only — **zero Mathlib, zero Std/Batteries, zero `sorry`, zero custom axioms**.  
**Parent abstract framework:** `/workspace/research/formal-completion/CorePushforward.lean` (`LeftOreAlgebra`, `OreAction`, `pushforward_word_tracked`, `pushforward_word_seed`, `pushforward_word_hom`).

---

## 1. What Is Now Formally `[proved]`

We close the `[paper]` link between the abstract core-Lean pushforward theorems in `CorePushforward.lean` and concrete operator algebras over exact rationals `Q` and rational functions `Q(x)`:

1. **Exact rational field `Q`** (`CoreRat.lean`): `[proved]`
   - Defined as canonical reduced pairs `(num : Int, den : Nat)` with `den > 0` and `Nat.gcd num.natAbs den = 1`, decidable equality, exact arithmetic, and a complete `CoreField Q` instance.
2. **General Ore extension `D[T; σ, δ]`** (`SkewPoly.lean`): `[proved]`
   - For **any** division ring `D` (`CoreDivRing D`), any injective ring endomorphism `σ : D → D`, and any `σ`-derivation `δ : D → D` (`T · a = σ(a) · T + δ(a)`):
     - Canonical trailing-zero-free representation `SkewPoly D σ δ` with `CoreRing` axioms.
     - Leading-term formula `leadCoeff (p · q) = leadCoeff p · σ^{deg p}(leadCoeff q)` and no zero divisors (`mul_ne_zero`).
     - Constructive left division with remainder (`leftDivMod`) and constructive Left Euclidean Algorithm proving the **Left Ore condition** (`left_ore`).
     - Instantiates `CorePushforward.LeftOreAlgebra (SkewPoly D σ δ)` (`SkewPoly.toLeftOreAlgebra`).
     - Instantiates `CorePushforward.OreAction (toLeftOreAlgebra D σ δ) M` (`SkewPoly.toOreAction`) for any `SkewModule σ δ M`, preserving `mzero`.
3. **Commutative polynomials `Poly K` and rational function field `RatFunc K = K(x)`** (`RatFunc.lean`): `[proved]`
   - `Poly K := SkewPoly K id 0` with `mul_comm`, formal derivation `d/dx`, dilation automorphisms `x ↦ c·x` (`c ≠ 0`), and Mahler endomorphisms `x ↦ x^m` (`m ≥ 1`).
   - `RatFunc K` as the fraction field of `Poly K` (`CoreField (RatFunc K)` with decidable equality via cross-multiplication), with lifted `RatFunc.deriv`, `RatFunc.substScale c hc`, and `RatFunc.substPow m hm`.
4. **Concrete `LeftOreAlgebra` and `OreAction` instances** (`ConcreteInstances.lean`): `[proved]`
   - `diffOpLeftOre : LeftOreAlgebra (Q(x)⟨D⟩)` with `diffOpRatFuncAction` on `Q(x)`.
   - `dilOpLeftOre c hc : LeftOreAlgebra (Q(x)⟨S_c⟩)` for any `c ∈ Qˣ`, with `dilOpRatFuncAction` on `Q(x)`.
   - `mahlerOpLeftOre m hm : LeftOreAlgebra (Q(u)⟨S_m⟩)` for any `m ≥ 1`, with `mahlerOpRatFuncAction` on `Q(u)`.
   - `constOpLeftOre : LeftOreAlgebra (Q⟨T⟩)` with concrete `OreAction`s `constDiffFpsAction` and `constDilFpsAction c` on **formal power series `FPS := Nat → Q`**.
5. **Concrete seed pushforward theorems** (`ConcreteInstances.lean`, seeds from `cgmp-proofs/seeds.c`): `[proved]`
   - `D1_exp`: `L_exp = D - 1 ∈ Q⟨D⟩` formally proved to annihilate the actual formal power series `expFPS(n) = 1/n!` (`L_exp_annihilates_expFPS`), yielding `D1_exp_all_words_hom` for every finite word `w` in `Q⟨D⟩`, plus explicit 2-step concrete word `D1_exp_concrete_word_INT_DIFF` (`[INT, DIFF]`).
   - `cantor_egf`: `L_cantor = S_3 - (1/2)(1 + u^2) ∈ Q(u)⟨S_3⟩` proved nonzero, yielding `cantor_egf_all_words_hom` for all finite words in `Q(u)⟨S_3⟩`.
   - `takagi_egf`: `L_takagi = S_2 - (1/4)(1 + u) ∈ Q(u)⟨S_2⟩` proved nonzero, yielding `takagi_egf_all_words_tracked` (`Lₙ fₙ = Qₙ(R₀)` with `Lₙ, Qₙ ≠ 0`) via `CorePushforward.pushforward_word_seed` for all nonempty finite words in `Q(u)⟨S_2⟩`.
   - `B1_bivariate_partition_P_x_q`: `L_B1 = S_{1/2} - (1 - (1/2)x) ∈ Q(x)⟨S_{1/2}⟩` (`B1_all_words_hom`).
   - `D2_bessel_J0`: `L_bessel = D^2 + (1/x) D + 1 ∈ Q(x)⟨D⟩` (`D2_bessel_all_words_hom`).
   - `M1_y_E4_quarter`: `L_M1 = D^2 + ((216x - 144)/(144x^2 - 144x)) D + 5/(144x^2 - 144x) ∈ Q(x)⟨D⟩` (`M1_y_E4_quarter_all_words_hom`).

---

## 2. What Remains `[paper]` (Honest Scope)

- **Multi-generator coupled algebras `K⟨D, S₁, …, S_k⟩`** (with simultaneous `D` and multiple `S_r` over `K = Q(x, e^{rx})`, e.g., mixed `D`+`S_{1/3}` words for Cantor/Takagi): their Left Ore property is proved in the separate Mathlib-based development `/workspace/research/ore-lean-general/NonConstOre.lean` via finite-dimensional `K`-vector space dimension counting, not yet ported to pure core Lean. (Note: our `SkewPoly` theorem works over any *division ring* `CoreDivRing D`, so constructing the noncommutative Ore skew-field of fractions `Frac(K⟨D⟩)` in core Lean would immediately yield `Frac(K⟨D⟩)[S; σ, 0]` as an instance.)
- **Concrete module actions of `Q(x)⟨D⟩`, `Q(x)⟨S_c⟩`, and `Q(u)⟨S_m⟩` on formal Laurent series `Q((x))` or analytic function spaces**: here `Q(x)⟨D⟩`, `Q(x)⟨S_c⟩`, and `Q(u)⟨S_m⟩` are concretely instantiated on `Q(x)` (and `Q⟨D⟩`, `Q⟨S_c⟩` on `FPS = Nat → Q`), while the seed theorems for `cantor_egf`, `takagi_egf`, `B1`, `D2`, `M1` are universally quantified over any `SkewModule M` of the concrete algebra (for `cantor_egf`/`takagi_egf`, realizing `Q(e^x)` inside `Q((x))` requires proving transcendence of `e^x` over `Q`).

---

## 3. Axiom Audit (`AuditConcrete.lean`)

All main definitions and theorems depend **only** on standard Lean 4 kernel axioms (zero `sorry`, zero custom axioms):

- `CoreConcrete.Q.instCoreField`: `[propext, Quot.sound]` (no `Classical.choice`; from `Int` arithmetic/simplification).
- `CoreConcrete.SkewPoly.toLeftOreAlgebra`, `CoreConcrete.SkewPoly.toOreAction`, `constOpLeftOre`, `constDiffFpsAction`, `diffOpLeftOre`, `diffOpRatFuncAction`, `dilOpLeftOre`, `dilOpRatFuncAction`, `mahlerOpLeftOre`, `mahlerOpRatFuncAction`, and all seed theorems in `CoreConcrete.Seeds`: `[propext, Classical.choice, Quot.sound]`.
  - Where `Quot.sound` / `propext` appear: `RatFunc K := Quot FracRel` (fraction-field quotient) and `funext` on `FPS := Nat → Q`.
  - Where `Classical.choice` appears: `by_cases` in `SkewPoly.lean` (which expands to `Classical.em` even on decidable equality/order predicates).

---

## 4. Files and Rebuild Instructions

| File | Role |
|---|---|
| `CoreAlgebra.lean` | Core `CoreRing`, `CoreCommRing`, `CoreDivRing`, `CoreField`, `InjRingEndo`, `SkewDeriv`, `SkewModule` |
| `CoreRat.lean` | Exact reduced rationals `Q` and `CoreField Q` |
| `SkewPoly.lean` | Ore extension `D[T; σ, δ]`, constructive left Euclidean division & Left Ore, `LeftOreAlgebra` and `OreAction` instances |
| `RatFunc.lean` | Commutative `Poly K`, fraction field `RatFunc K = K(x)`, lifted `d/dx`, `substScale`, `substPow` |
| `ConcreteInstances.lean` | Concrete `Q(x)⟨D⟩`, `Q(x)⟨S_c⟩`, `Q(u)⟨S_m⟩`, `Q⟨T⟩` on `FPS`, and concrete seed pushforward theorems |
| `AuditConcrete.lean` | `#print axioms` audit on all 19 main declarations |
| `run_all.sh` | Clean single-file build + axiom audit + sorry/axiom grep check |

Rebuild from scratch:
```bash
bash /workspace/research/lean-concrete-link/run_all.sh
```
