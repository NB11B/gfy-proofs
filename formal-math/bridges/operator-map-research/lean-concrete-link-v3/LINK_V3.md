# Core-Lean Concrete Link v3 (`lean-concrete-link-v3`)

**Toolchain:** Pure Lean 4.34.1 core (`~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean`) — **zero Mathlib, zero Std/Batteries, zero `lake` builds**.
**Directory:** `/workspace/research/lean-concrete-link-v3/` (v2 at `/workspace/research/lean-concrete-link-v2/` left untouched).
**Status:** `run_all.sh` exits **0** on a clean rebuild (all `.olean` removed first). All **12** modules and **90** audited declarations (49 carried over from v2 + 41 new in v3) compile cleanly with **0 `sorry`**, **0 `Classical.choice`**, and **0 custom axioms** `[proved]`. Negative regression test (injecting `Classical.em`) exits **1** `[proved]`.

---

## 1. What Is Closed in v3

v2 left three items at `[paper]`:
1. Concrete coefficient fields such as `Q(x, e^{rx})` for additive shifts `S_h`;
2. Several Mahler shifts at once, `Q(x)⟨D, S_{m₁}, S_{m₂}⟩`;
3. Analytic function spaces.

v3 closes **(1)** and **(2)** completely in choice-free core Lean, and delivers a first choice-free piece of **(3)** (`ConvFPS`, power series with rational radius-of-convergence bounds) while stating precisely what still blocks full analytic spaces.

---

## 2. Concrete Exponential Field `Q(c)(x)(E)` with Additive Shift `S_h` (`ExpRatField.lean`)

### 2.1 Honest Account of What Is Modeled
The target differential-difference field is `Q(x, e^{rx})` with `D = d/dx` (`D(x) = 1`, `D(e^{rx}) = r e^{rx}`) and additive shift `S_h : x ↦ x + h`, `e^{rx} ↦ e^{rh} · e^{rx}`. Because `e^{rh} ∉ Q` for nonzero rational `rh`, we model the field concretely as a **3-stage tower of `RatFunc` fields** `[proved]`:

1. **`ConstField := RatFunc Q` (`Q(c)`):** `c = RatFunc.var` is a formal transcendental constant modeling `e^{rh}`. By Lindemann–Weierstrass `[literature]`, for every nonzero rational `rh ∈ Q^×`, `e^{rh}` is transcendental over `Q`, so `Q(e^{rh}) ≅ Q(c)` as a field.
2. **`BaseXField := RatFunc ConstField` (`Q(c)(x)`):** `x = RatFunc.var`, equipped with `RatFunc.deriv` (`D(c) = 0, D(x) = 1`) and the additive shift `RatFunc.substShift h : x ↦ x + h` lifted from `Poly.substShift` (`[proved]`: injective with inverse `substShift (-h)`, commutes with `D` with twist `u = 1`, and pairwise commutes `substShift h₁ ∘ substShift h₂ = substShift h₂ ∘ substShift h₁`).
3. **`ExpField := RatFunc BaseXField` (`Q(c)(x)(E)`):** `E = RatFunc.var` models `e^{rx}` as a transcendental over `Q(c)(x)` (matching the classical transcendence of `e^{rx}` over `C(x)` `[literature]`).
   - **Derivation `ExpRat.expDeriv r`:** lifted via generic quotient rule `RatFunc.liftDeriv` from `Poly.expDeriv` (`D(a + E·Q) = δ₁(a) + E·(r·Q + D(Q))`), satisfying `D(c) = 0`, `D(x) = 1`, `D(E) = r·E` `[proved]`.
   - **Shift `ExpRat.expShift h`:** lifted via `RatFunc.liftEndo` from `Poly.expShiftEndo` (`σ(a + E·Q) = τ_h(a) + c·E·σ(Q)`), satisfying `S_h(c) = c`, `S_h(x) = x + h`, `S_h(E) = c·E` `[proved]`.
   - **Exact commutation (`ExpRat.expDeriv_expShift`):** `D ∘ S_h = 1 · S_h ∘ D` (twist `u = 1`) `[proved]`.

**Honest scope boundaries of this model:**
- `c` is a single independent transcendental parameter per `(r, h)` pair. If one simultaneously adjoins multiple shifts `S_{h₁}, S_{h₂}` with commensurate rational steps (e.g. `h₂ = 2 h₁`), the algebraic relation `e^{r h₂} = (e^{r h₁})^2` would be encoded by using `c^2` for `S_{2 h₁}` (straightforward in `Q(c)`); for incommensurate rates/shifts over `Q`, Schanuel-type independence is not asserted.
- The module is `ExpField = Q(c)(x)(E)` itself (which contains all formal polynomials `∑ a_{i,j} x^i E^j` and rational expressions in `x, E`), not a real/complex analytic function space.

### 2.2 Key Theorems (`ExpRatField.lean`) `[proved]`
- `CoreConcrete.ExpRat.expShiftCtx (r h : Q) : CoreDDFieldCtx ExpField 1`
- `CoreConcrete.ExpRat.expShiftLeftOre (r h : Q) : CorePushforward.LeftOreAlgebra (MultiOre (expShiftCtx r h))`
- `CoreConcrete.ExpRat.expShiftAction (r h : Q) : CorePushforward.OreAction (expShiftLeftOre r h) ExpField`
- **Coupled Seed 1 (Fermi–Dirac / logistic, coefficients in `Q(c, E)`):**
  `L_fermi = (1 + c·E) S_1 + (1 + E) D - 1 ∈ Q(c)(x, E)⟨D, S_1⟩`
  - `fermiElem_ne_zero`: `1 / (1 + E) ≠ 0`
  - `L_fermi_ne_zero`: `L_fermi ≠ 0`
  - `L_fermi_annihilates_fermiElem`: `L_fermi(1 / (1 + E)) = 0`
  - `L_fermi_nontrivial`: `L_fermi(1) ≠ 0` (in fact `c·E`, confirming `L_fermi` is not a trivial annihilator)
  - `fermi_all_words_hom` & `fermi_elem_all_words_hom`: all-words homogeneous pushforward theorem for `L_fermi` (and specialized to `1/(1+E)`).
- **Coupled Seed 2 (exponential-rational, coefficients in `Q(c, x)`, witness `E/x = e^x/x`):**
  `L_xexp = (x + 1) S_1 + c·x·D - c·(2x - 1) ∈ Q(c)(x, E)⟨D, S_1⟩`
  - `expDivXElem_ne_zero`: `E / x ≠ 0`
  - `L_xexp_ne_zero`: `L_xexp ≠ 0`
  - `L_xexp_annihilates_expDivX`: `L_xexp(E / x) = 0`
  - `L_xexp_nontrivial`: `L_xexp(1) ≠ 0`
  - `xexp_all_words_hom` & `xexp_elem_all_words_hom`: all-words homogeneous pushforward theorem for `L_xexp` (and specialized to `E/x`).

---

## 3. Multi-Generator Mahler Algebras `Q(x)⟨D, S_{m₁}, …, S_{m_k}⟩` (`MultiMahler.lean`)

### 3.1 Arbitrary `k` Commuting Mahler Shifts with Non-Constant Twists `[proved]`
For any `k : Nat` and `ms : Fin k → Nat` with `1 ≤ ms r`:
- `ratFunc_substPow_comm`: `σ_{m₁} ∘ σ_{m₂} = σ_{m₂} ∘ σ_{m₁}` on `RatFunc K` (via `Poly.substPow_comp : σ_{m₁} ∘ σ_{m₂} = σ_{m₁·m₂}`).
- `ratFunc_mahler_u_comm`: the non-constant twists `u_r = m_r · x^{m_r - 1}` satisfy `u_{m₁} · σ_{m₁}(u_{m₂}) = (m₁ m₂) x^{m₁ m₂ - 1} = u_{m₂} · σ_{m₂}(u_{m₁})`.
- `ratFuncMultiMahlerCtx`, `ratFuncMultiMahlerLeftOre`, `ratFuncMultiMahlerAction`: concrete `CoreDDFieldCtx (RatFunc Q) k`, `LeftOreAlgebra`, and `OreAction` on `Q(x)` for arbitrary `k`.

### 3.2 Concrete Instantiation `Q(x)⟨D, S_2, S_3⟩` and Coupled Three-Generator Seed `[proved]`
Specialized to `k = 2`, `m₀ = 2`, `m₁ = 3`:
- `mahler23LeftOre`, `mahler23Action`: concrete `LeftOreAlgebra` and `OreAction` of `Q(x)⟨D, S_2, S_3⟩` on `Q(x)`.
- **Coupled Seed `L_mahler23`:**
  `L_{2,3} = (1 + x + x^2) S_3 + (1 + x) S_2 + (1 - x) D - 3 ∈ Q(x)⟨D, S_2, S_3⟩`
  - `geomRat_ne_zero`: `f(x) = 1 / (1 - x) ≠ 0` in `Q(x)`
  - `L_mahler23_ne_zero`: `L_{2,3} ≠ 0`
  - `L_mahler23_annihilates_geomRat`: `L_{2,3}(1 / (1 - x)) = 0`
  - `L_mahler23_nontrivial`: `L_{2,3}(1) ≠ 0` (in fact `x^2 + 2x - 1`)
  - `mahler23_all_words_hom` & `mahler23_geomRat_all_words_hom`: all-words homogeneous pushforward theorem for `L_{2,3}` on `Q(x)` (and specialized to `1/(1-x)`).

---

## 4. Convergent Power Series with Rational Radius Bounds (`ConvergentFPS.lean`) & What Blocks Full Analytic Spaces

### 4.1 What Is Proved in `ConvergentFPS.lean` `[proved]`
- Choice-free order `Q.le`, absolute value `Q.abs`, and `Q.max` on `Q`, with triangle inequality, multiplicativity of `|·|`, and `n + 1 ≤ 2^n`.
- `HasRatRadius (f : FPS) : Prop := ∃ (M R : Q), 0 ≤ M ∧ 0 ≤ R ∧ ∀ n, |f n| ≤ M · R^n` (implying absolute convergence on `|x| < 1/R`).
- `ConvFPS := { f : FPS // HasRatRadius f }` is closed under `0`, `+`, `Q`-scaling, `D` (radius bound `R ↦ 2R`), and `S_c` (radius bound `R ↦ |c|R`), without eliminating `∃` into `Type` (hence 100% choice-free).
- `constDilConvModule` & `multiConstDilConvAction`: concrete `CoreDDModuleCtx` and `OreAction` of `Q⟨D, S_{c₁}, …, S_{c_k}⟩` on `ConvFPS`.
- Concrete witnesses `expConvFPS` (`M = 1, R = 1`) and `geomConvFPS a` (`M = 1, R = |a|`), plus `A3_convFPS_all_words_hom` on `ConvFPS`.

### 4.2 What Still Stands in the Way of Full Analytic Function Spaces in Core Lean `[paper]`
1. **Real and complex fields `R, C` without Mathlib/choice:** constructing Cauchy or Dedekind reals `R` (and `C = R × R`) constructively in core Lean, together with completeness (lub/Cauchy convergence) without `Classical.choice` (note: extracting a modulus of convergence from an existential `∀ ε > 0, ∃ N, ...` requires either countable choice or carrying explicit moduli in `Type`).
2. **Pointwise evaluation & topology:** proving that a `ConvFPS` evaluates to an actual function `D(0, 1/R) → C` whose complex derivative equals the termwise derivative `FPS.deriv`.
3. **Complex analysis infrastructure:** path/contour integration, Cauchy's integral formula, identity theorem, analytic continuation, and branch cuts (needed to connect formal series solutions to global meromorphic/modular/automorphic functions and to justify pole-free continuation across domains).
4. **Closure of `ConvFPS` under division by `Q[x]` / rational-function coefficients:** lifting `Q(x)⟨D, S_c⟩` to act on germs of meromorphic functions (combining `LaurentSeries.lean` with `ConvergentFPS.lean`) is feasible in core Lean without `R/C`, and is a natural next constructive step.

---

## 5. Axiom Audit & Verification Summary `[proved]`

| Check | Result |
|---|---|
| Clean rebuild (`bash run_all.sh`, all `.olean` deleted first) | **Exit code 0** |
| Modules compiled | **12 / 12** (9 from v2 + `MultiMahler`, `ExpRatField`, `ConvergentFPS`) |
| Audited declarations (`AuditConcrete.lean`) | **90 / 90** (49 from v2 + 13 `MultiMahler` + 22 `ExpRatField` + 6 `ConvergentFPS`) |
| Axioms used across all 90 declarations | **ONLY `[propext, Quot.sound]`** (0 `Classical.choice`, 0 `sorryAx`, 0 custom axioms) |
| Negative regression test (injected `Classical.em` in scratch copy) | **Exit code 1** (`FAIL: forbidden axiom 'Classical.choice'`) |
| `lean-concrete-link-v2` untouched | Verified |

## Review note (Grok Bot, 2027-01-01 8:58 PM ET)
- I reran run_all.sh: exit 0, 12/12 modules, 90/90 declarations on [propext, Quot.sound] only.
- I checked all three seed annihilations by hand (r = h = 1): L_fermi(1/(1+E)) = 1 − E/(1+E) − 1/(1+E) = 0; L_xexp(E/x) = cE[1 + (x−1)/x − (2x−1)/x] = 0; L_{2,3}(1/(1−x)) = 3/(1−x) − 3/(1−x) = 0.
- Scope: c and E are formal transcendentals. Identifying Q(c) with Q(e^{rh}) and E with e^{rx} uses Lindemann–Weierstrass and the transcendence of e^{rx} over Q(c)(x) [literature], not the Lean. The seeds are built witnesses of the structure, not new identities. ConvFPS bounds coefficients only; there is no analytic evaluation yet.
