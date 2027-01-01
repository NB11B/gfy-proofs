# Generalized Multi-Base Ore Algebra Proofs (Lean 4)

**Workspace:** `/workspace/research/ore-lean-general/`  
**Toolchain:** Lean 4.34.1 + Mathlib (via `/workspace/gln-verify/repo`), importing `/workspace/research/ore-lean/oleans` and Stage 10/11 oleans  
**Git status:** Local only (no commits, no pushes).  
**Notation rule:** Exact fractions and exact symbols only — zero mathematical decimals.  

---

## Verification & Audit Summary

All 5 Lean files compile cleanly via `./compile.sh <absolute-path>` with **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, and **0 custom axioms**:

| File | Targets Covered | Main Audited Theorems | Status |
|---|---|---|---|
| `ConstantTwistInstantiations.lean` | Target 1 (1a, 1b, 1c) | 20 | Compiled cleanly |
| `NonConstOre.lean` | Target 2 (Part A: algebra) | 10 | Compiled cleanly |
| `MahlerExample.lean` | Target 2 (Part B: Mahler + Thue–Morse) | 9 | Compiled cleanly |
| `InfiniteAndNonCommuting.lean` | Target 3 & Target 4 (Stretch) | 9 | Compiled cleanly |
| `AuditGeneral.lean` / `audit_general.out` | Axiom audit | **48 total** | Compiled cleanly; every theorem depends only on `[propext, Classical.choice, Quot.sound]` (or subset) |

---

## Target Status Summary

| Target | Scope | Status | Notes |
|---|---|---|---|
| **Target 1a** | Constant-twist instantiation: q-shift `σ(x) = qx` on `ℚ(x) ⊆ FractionRing (PowerSeries ℚ)` (`k = 1`), with exact power-series identities and q-holonomic proofs for `e_q(x)` and `E_q(x)`, plus closure under `+`, `D`, `S_q`, and `Fix(·; J_q)` | **Done** | Works for all `q ∈ ℚ \ {0}` with `∀ n, q^{n+1} ≠ 1`. |
| **Target 1b** | Constant-twist instantiation: ordinary shift `σ(x) = x + 1` on `ℚ(x) = FractionRing (Polynomial ℚ)` (`k = 1`, twist `q = 1`), with concrete difference equation `x·(1/x) - (x+1)·S(1/x) = 0` and closure under `+`, `D`, `S` | **Done** | Full differential-difference context on `ℚ(x)`; pure difference / P-recursive sequences correspond to the `D`-free subalgebra `ℚ(n)⟨S⟩`. |
| **Target 1c** | Constant-twist instantiation: trivial `k = 0` case (`ρ = 0`) over `ℚ(x)`, recovering D-finite / holonomic closure, with concrete example `exp(x)` and closure under `+`, `-`, `D`, `J`, `M_x`, `Fix(·; J)` | **Done** | Specializes `MultiBaseOre` at `k = 0` with no new algebra needed. |
| **Target 2** | Non-constant twist `δ(σ_r a) = u_r · σ_r(δ a)` with `u_r ∈ Kˣ` arbitrary (not constant): recursive normal-form commutation `S^e D^i = ∑_{j=0}^i c_{e,i,j} D^j S^e`, no zero divisors, left Ore property, action compatibility, abstract closure, concrete Mahler instantiation `σ(x) = x^m` (`u = m x^{m-1}`), and Thue–Morse product `T(x) = ∏_{k ≥ 0} (1 - x^{2^k})` with exact truncation/limit, functional equation, uniqueness, and Mahler-DD closure | **Done** | Generalizes `MultiBaseOre` cleanly while reusing its `MultiIdx` / `multiSubDeg` combinatorics verbatim. |
| **Target 3** | Infinitely many commuting substitutions: formalizes the `finrank` obstruction (infinite degree-1 ball for `ι = ℕ`) AND proves the directed-union resolution (`InfDDFieldCtx K ι`, `inf_left_ore_directed`, and full closure under `+`, `smul`, `D`, and every `S_i`) | **Done** | Direct `finrank` on one global ball fails, but every finite word lives in a finite subalgebra, so the directed union still satisfies Left Ore and closure. |
| **Target 4 (Stretch)** | Non-commuting substitutions (modular group `T(τ) = τ + 1`, `S(τ) = -1/τ` and free associative algebra `K⟨X, Y⟩`): proves `T ∘ S ≠ S ∘ T`, exponential word growth breaking the `finrank` pigeonhole bound for every `N`, and failure of the Left Ore property in `K⟨X, Y⟩` | **Done** | Pinpoints all three obstructions: abelian normal form breaks, polynomial growth fails, and Left Ore fails. |

---

## Theorem Catalog (48 Audited Main Theorems)

### Target 1a — q-Shift / q-Holonomic (`ConstantTwistInstantiations.lean`)

| Theorem | Informal Mathematical Statement |
|---|---|
| `OreGeneral.qExp_qDiff_eq` | For all `q ∈ ℚ` with `∀ n, q^{n+1} ≠ 1`, the q-exponential `e_q(x) = ∑ x^n / (q; q)_n` satisfies `(1 - x) · e_q(x) = e_q(qx)` in `ℚ[[x]]`. |
| `OreGeneral.qExp_isQHolonomic` | `e_q(x)` is q-holonomic (`IsQHolonomic q hq`) in `qShiftModuleCtx q hq`. |
| `OreGeneral.qEuler_qDiff_eq` | The Euler q-product series `E_q(x) = ∑ (-1)^n q^{n(n-1)/2} x^n / (q; q)_n` satisfies `E_q(x) = (1 - x) · E_q(qx)` in `ℚ[[x]]`. |
| `OreGeneral.qEuler_isQHolonomic` | `E_q(x)` is q-holonomic in `qShiftModuleCtx q hq`. |
| `OreGeneral.qHolonomic_add` | Closure of q-holonomic power series under addition. |
| `OreGeneral.qHolonomic_D` | Closure of q-holonomic power series under differentiation `D`. |
| `OreGeneral.qHolonomic_Sq` | Closure of q-holonomic power series under the q-shift `S_q`. |
| `OreGeneral.qHolonomic_fix_Jq` | Closure of q-holonomic power series under `Fix(·; J_q)`. |

### Target 1b — Ordinary Shift `σ(x) = x + 1` on `ℚ(x)` (`ConstantTwistInstantiations.lean`)

| Theorem | Informal Mathematical Statement |
|---|---|
| `OreGeneral.invX_shift_eq` | In `ℚ(x)`, `x · (1/x) - (x + 1) · (1/(x + 1)) = 0`. |
| `OreGeneral.invX_isShiftDD` | `1/x` is differential-difference (`IsMultiDD`) in `shiftModuleCtx` (twist `q = 1`). |
| `OreGeneral.shiftDD_add` | Closure of ordinary-shift DD functions on `ℚ(x)` under addition. |
| `OreGeneral.shiftDD_D` | Closure under differentiation `d/dx`. |
| `OreGeneral.shiftDD_S` | Closure under the shift `x ↦ x + 1`. |

### Target 1c — Trivial `k = 0` Case / D-Finite Closure (`ConstantTwistInstantiations.lean`)

| Theorem | Informal Mathematical Statement |
|---|---|
| `OreGeneral.expSeries_one_isDFinite` | `exp(x)` satisfies `(D - 1) exp(x) = 0` and is D-finite (`k = 0` `IsMultiDD` over `ℚ(x)`). |
| `OreGeneral.dfinite_add` | D-finite closure under addition. |
| `OreGeneral.dfinite_sub` | D-finite closure under subtraction. |
| `OreGeneral.dfinite_D` | D-finite closure under differentiation `D`. |
| `OreGeneral.dfinite_J` | D-finite closure under integration `J` (pullback by `D`). |
| `OreGeneral.dfinite_Mx` | D-finite closure under multiplication by `x`. |
| `OreGeneral.dfinite_fix_J` | D-finite closure under `Fix(·; J)` (pullback by `D - 1`). |

### Target 2a — Non-Constant Twist Multi-Base Ore Algebra (`NonConstOre.lean`)

| Theorem | Informal Mathematical Statement |
|---|---|
| `NonConstOre.ncOreMul_ne_zero` | **Domain property:** in `NonConstOreOp K k` with arbitrary nonzero twists `u_r ∈ Kˣ`, `P ≠ 0 ∧ Q ≠ 0 → P * Q ≠ 0`. |
| `NonConstOre.nc_left_ore` | **Left Ore property:** for any nonzero `P, Q ∈ NonConstOreOp K k`, there exist nonzero `U, V` with `U * P = V * Q`. |
| `NonConstOre.NonConstDDModuleCtx.eval_ncOreMul` | Action compatibility: `eval (P * Q) f = eval P (eval Q f)`. |
| `NonConstOre.NonConstDDModuleCtx.isNonConstDD_iff_isNonConstDDHom` | Equivalence of inhomogeneous and homogeneous non-constant-twist DD. |
| `NonConstOre.NonConstDDModuleCtx.isNonConstDD_add` | Closure under addition. |
| `NonConstOre.NonConstDDModuleCtx.isNonConstDD_smul` | Closure under `K`-scalar multiplication. |
| `NonConstOre.NonConstDDModuleCtx.isNonConstDD_sub` | Closure under subtraction. |
| `NonConstOre.NonConstDDModuleCtx.isNonConstDD_D` | Closure under differentiation `D`. |
| `NonConstOre.NonConstDDModuleCtx.isNonConstDD_S` | Closure under each substitution generator `S_i`. |
| `NonConstOre.NonConstDDModuleCtx.isNonConstDD_of_eval_op` | Master pullback theorem: `P ≠ 0` and `eval P g` DD implies `g` DD. |

### Target 2b — Concrete Mahler Instantiation & Thue–Morse (`MahlerExample.lean`)

| Theorem | Informal Mathematical Statement |
|---|---|
| `OreGeneral.D_mahlerSub` | Non-constant twist identity on `ℚ[[x]]`: `D (M_m f) = (m x^{m-1}) · M_m (D f)` for all `m ≥ 1`. |
| `OreGeneral.mahlerDD_D` | Closure of Mahler-DD series under differentiation `D`. |
| `OreGeneral.mahlerDD_add` | Closure of Mahler-DD series under addition. |
| `OreGeneral.mahlerDD_M` | Closure of Mahler-DD series under the Mahler substitution `M_m`. |
| `OreGeneral.thueMorseProd_coeff_eq` | Truncation/limit theorem: for every `N` and `n < 2^N`, `coeff n (∏_{k=0}^{N-1} (1 - x^{2^k})) = (-1)^{s_2(n)}`. |
| `OreGeneral.thueMorsePS_mahler_eq` | Exact Mahler functional equation `T(x) = (1 - x) · T(x²)` in `ℚ[[x]]`. |
| `OreGeneral.thueMorsePS_unique` | `T(x)` is the unique series in `ℚ[[x]]` with constant term `1` satisfying `f(x) = (1 - x) · f(x²)`. |
| `OreGeneral.thueMorsePS_isMahlerDD` | `T(x)` is Mahler-DD (`m = 2`) over `ℚ(x)`. |
| `OreGeneral.D_thueMorsePS_isMahlerDD` | `D(T(x))` is Mahler-DD (`m = 2`) over `ℚ(x)`. |

### Target 3 — Infinitely Many Commuting Substitutions (`InfiniteAndNonCommuting.lean`)

| Theorem | Informal Mathematical Statement |
|---|---|
| `OreGeneral.inf_deg1_ball_infinite` | **Obstruction:** for `ι = ℕ`, the degree-1 ball `{(a, e) : a + ∑ e_i ≤ 1}` is infinite, so a single global `Module.finrank` bound fails. |
| `OreGeneral.inf_left_ore_directed` | **Directed-union Left Ore:** any two nonzero operators on finite tuples `f₁, f₂` have nonzero common left multiples in the combined finite subalgebra `Fin.append f₁ f₂`. |
| `OreGeneral.isInfDD_add` | Directed-union DD closure under addition. |
| `OreGeneral.isInfDD_smul` | Directed-union DD closure under `K`-scalar multiplication. |
| `OreGeneral.isInfDD_D` | Directed-union DD closure under `D`. |
| `OreGeneral.isInfDD_S` | Directed-union DD closure under any generator `S_i` (`i ∈ ι`). |

### Target 4 (Stretch) — Non-Commuting Substitutions & Modular Group (`InfiniteAndNonCommuting.lean`)

| Theorem | Informal Mathematical Statement |
|---|---|
| `OreGeneral.modT_modS_ne_comm` | On `ℚ(τ)`, `T(S(τ)) = -1/(τ+1) ≠ -1/τ + 1 = S(T(τ))`: the modular generators do not commute, breaking the `ℕ^k` normal form. |
| `OreGeneral.freeMonoid_pigeonhole_fails` | For all `d ≥ 1` and all `N ∈ ℕ`, `2 · (2^{N+1} - 1) ≤ 2^{N+d+1} - 1`: exponential word growth breaks the `finrank` pigeonhole inequality for every `N`. |
| `OreGeneral.free_algebra_not_left_ore` | In the free associative algebra `K⟨X, Y⟩`, `X` and `Y` admit no nonzero common left multiple `U · X = V · Y`. |

---

## Scope of the Structure

The Lean-checked non-constant-twist multi-base Ore algebra (`NonConstOre.lean`) and its instantiations establish that a **single algebraic structure** — a differential field `(K, δ)` with finitely many (or a directed union of) pairwise-commuting injective endomorphisms `σ_r` satisfying `δ(σ_r a) = u_r · σ_r(δ a)` for arbitrary nonzero twists `u_r ∈ Kˣ` — now covers all of the following classes of mathematics with machine-checked domain, Left Ore, and closure theorems:

| Mathematical Class | Base Field `K` | Substitutions `σ_r` | Twist `u_r` | Lean-Checked Status |
|---|---|---|---|---|
| **D-finite / Holonomic** (`ρ = 0`) | `ℚ(x)` | None (`k = 0`) | — | **Covered** (`ConstantTwistInstantiations.lean`: `exp(x)`, closure under `+, -, D, J, M_x, Fix(·; J)`) |
| **q-Holonomic / q-Difference** | `ℚ(x)` | `σ(x) = qx` (`k = 1`, or multiple `q_r`) | Constant `u = q` | **Covered** (`ConstantTwistInstantiations.lean`: `e_q(x)`, `E_q(x)`, closure under `+, D, S_q, Fix(·; J_q)`) |
| **Differential-Difference / Shift** | `ℚ(x)` | `σ(x) = x + 1` | Constant `u = 1` | **Covered** (`ConstantTwistInstantiations.lean`: `1/x`, closure under `+, D, S`; pure difference / P-recursive recurrences sit in the `D`-free subalgebra) |
| **Fractal DD** (Cantor, Takagi, multi-base) | `ℚ(x, e^{ρx})` | `σ_r(x) = a_r x` | Constant `u_r = a_r` | **Covered** (`/workspace/research/ore-lean/MultiBaseOre.lean` & `MultiBaseFixClosure.lean`) |
| **Mahler / Automatic Sequences** | `ℚ(x)` | `σ(x) = x^m` (`m ≥ 2`) | **Non-constant** `u = m x^{m-1}` | **Covered** (`NonConstOre.lean` & `MahlerExample.lean`: Thue–Morse product `T(x)`, closure under `+, D, M_m`) |
| **Infinitely Many Commuting Substitutions** (e.g. all primes / all dilations) | `K` | `{σ_i}_{i ∈ ι}` commuting | Arbitrary `u_i ∈ Kˣ` | **Covered via directed union** (`InfiniteAndNonCommuting.lean`: global `finrank` fails, but finite-support directed union still satisfies Left Ore and closure) |
| **Non-Commuting Substitutions** (e.g. modular group `⟨τ ↦ τ+1, τ ↦ -1/τ⟩`) | `ℚ(τ)` | Non-commuting `T, S` | — | **Outside the structure** (`InfiniteAndNonCommuting.lean`: abelian normal form breaks, exponential growth breaks `finrank` pigeonhole, and Left Ore fails in `K⟨X, Y⟩`) |
