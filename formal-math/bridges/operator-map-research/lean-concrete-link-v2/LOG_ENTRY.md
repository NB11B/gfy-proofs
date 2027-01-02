# Log Entry — Core-Lean Formal Gaps Closed (`lean-concrete-link-v2`)

**Date:** 2027-01-01
**Folder:** `/workspace/research/lean-concrete-link-v2/` (v1 at `/workspace/research/lean-concrete-link/` preserved intact)
**Toolchain:** Pure Lean 4.34.1 core (no Mathlib, no Std/Batteries, no lake).

## Summary of Results `[proved]`
1. **Removed `Classical.choice` completely (18 → 0):**
   - Replaced all `by_cases`, `omega`, and `Classical.propDecidable`-triggering `simp` lemmas in `SkewPoly.lean` and supporting files with decidable case splits and explicit `Nat` arithmetic.
   - All 19 original v1 declarations + 30 new v2 declarations (49/49 total) now depend ONLY on `[propext, Quot.sound]`, with **0 `Classical.choice`**, **0 `sorryAx`**, and **0 custom axioms**.
2. **Ported multi-generator coupled Ore algebras `K⟨D, S₁, …, S_k⟩` to core Lean:**
   - Generalized `SkewPoly D σ δ` from `[CoreDivRing D]` to constructive `[LeftOreDomain D]` via left pseudo-division, proving `instance : LeftOreDomain (SkewPoly D σ δ)`.
   - Built `MultiGenOre.lean` (porting `NonConstOre.lean`'s `NonConstDDFieldCtx` and `NonConstDDModuleCtx` to core Lean for arbitrary `k : Nat`, supporting both constant and non-constant twists `u_i ∈ Kˣ`).
   - Instantiated `Q⟨D, S_{c₁}, …, S_{c_k}⟩` on `FPS`, `Q(x)⟨D, S_{c₁}, …, S_{c_k}⟩` on `Q(x)`, and non-constant-twist `Q(x)⟨D, S_m⟩` on `Q(x)` in `CoupledInstances.lean`.
   - Proved all-words pushforward theorems and nontriviality witnesses for genuinely coupled seeds from `cgmp-proofs/seeds.c`: `A3_weierstrass_ps_analog` (on `FPS` and `Q(x)`, with `eval L_A3 expFPS 0 = 47/32`), 3-generator `E1a_smooth_2_3` (in `Q⟨D, S_{1/2}, S_{1/3}⟩` on `FPS` with explicit nonzero solution `smooth23FPS`), and non-constant-twist `D · S_2 - 1` (in `Q(x)⟨D, S_2⟩` on `Q(x)`).
3. **Constructed formal Laurent series `Q((x))` action for `Q(x)⟨D⟩` (`LaurentSeries.lean`):**
   - Built `LaurentQ := Quot LaurentRel` with constructive polynomial division `divPoly` (zero `Classical.choice`), `RatFunc Q` scalar action, formal derivative, and `diffOpLaurentAction : CorePushforward.OreAction diffOpLeftOre LaurentQ`.
   - Proved all-words pushforward for the meromorphic seed `exp(x)/x` (`expDivX.coeffAt (-1) = 1`, annihilated by `x D + (1 - x)`).
4. **Hardened `run_all.sh` regression gate:**
   - Clean rebuild (`rm -f *.olean`), compiles all 9 modules, runs `AuditConcrete.lean`, statically checks for `sorry`/`admit`/custom `axiom`, and strictly parses `#print axioms` output so any `Classical.choice`, `sorryAx`, or unknown axiom fails with exit code 1.
   - Verified: clean rebuild exits **0** (49/49 declarations pass); negative test with injected `Classical.em` fails with exit code **1**.

## Remaining `[paper]` Items
- Analytic / Banach-space function actions.
- Concrete core-Lean field `Q(x, e^{rx})` for additive shifts (the `MultiOre` engine is already polymorphic over any `CoreDDFieldCtx K k`).
- Multi-Mahler `k ≥ 2` concrete instance (single Mahler + `D` is `[proved]`).
