# DTBR Operator Map — Stage 3: Repetition & Recursion Rules

**Date:** 2026-12-30  
**Scope:** Extends the Stage 1–2 fixed-size DTBR operator map (`operator_map.json`, schema v2.0) with repetition and recursion expressed as rules over the 36-tag Shadow Grammar catalog (`shadow.txt`, pp. 20–22; `e`-enclosure recurrence p. 9; iteration and stopping pp. 10–11).  
**Method:** Deterministic evaluation, with provenance labeled by how each candidate was chosen (no random sampling, no probabilistic or predictive framing). The evaluation is mechanical; the candidate lists are not all mechanical discoveries. See the provenance labels below. Exact `ℚ` (`Fraction`) arithmetic is used for every rational scheme; IEEE 754 float64 is used for transcendental catalog operators and strictly labeled `numerical_only` unless backed by a Lean 4 proof.  
**Verification:** 51 theorems proved in Lean 4 (`OperatorMapRecursion.lean`) with zero `sorry`, zero `native_decide`, and standard axioms only (`Classical.choice`, `Quot.sound`, `propext`), verified automatically via `verify_recursion_map.py`.

---

## 1. Declared Grammar & Bounds (Grok Bot's Choices)

All operator names match `stage2_catalog_ops.csv`:
- **20 unary real operators:** `inv`, `half`, `minus`, `sqr`, `exp`, `ln`, `sqrt`, `sigma`, `sin`, `cos`, `tan`, `arcsin`, `arccos`, `arctan`, `sinh`, `cosh`, `tanh`, `arsinh`, `arcosh`, `artanh`.
- **5 rational binary operators:** `add`, `sub`, `mul`, `div`, `avg`; plus 2 derived two-variable means `harm(a,b) = inv(avg(inv(a), inv(b)))` (purely rational) and `geom(a,b) = sqrt(mul(a,b))`.
- **Constants:** `1`, `-1`, `2` (plus `0 = sub(1,1)`).

Six recursive schemes are declared. Origin labels:

- `mechanical_grid`: systematic grid over declared catalog operators and the constants `{1, -1, 2}`. Used for `S1`, `S4`, and `S6`.
- `grid_over_hand_chosen_ingredients`: the cross product is mechanical, but some ingredients were chosen knowing where they lead. Used for `S2` (the 15 term generators, including factorial, Mercator, Leibniz, Basel, Wallis, and arctan series) and `S3` (`harm` and `geom` were added as derived means knowing they produce AHM, AGM, and GHM).
- `hand_written_candidate`: written individually. Used for the 8 `S5a` relaxation steps, the 12 `S5b` Newton steps, and the two `S2` routes previously labeled `hand_added` (shadow `e`-enclosure and the Machin-style pi series).

Filling counts by origin: `mechanical_grid` 130, `grid_over_hand_chosen_ingredients` 199, `hand_written_candidate` 22.
Route counts by origin: `mechanical_grid` 4, `grid_over_hand_chosen_ingredients` 15, `hand_written_candidate` 21.

`harm(a,b)` is evaluated as `2*a*b/(a+b)`, which uses `add`, `mul`, and `div`. The equivalent rewriting `inv(avg(inv(a), inv(b)))` uses `avg` and `inv`. `used_ops` records the union `{add, avg, div, inv, mul}`. `geom(a,b) = sqrt(mul(a,b))` records `{mul, sqrt}`.

Each `S6` filling is the same unary iteration as the corresponding `S1` unary filling, and is marked in `duplicate_of`.


1. **`S1_iter_unary` (50 fillings):** Unary iteration `a_{n+1} = f(a_n)`.
   - Step pool: all 20 unary catalog operators + all 30 partialized rational binary steps `B(c, a)` and `B(a, c)` for `B ∈ {add, sub, mul, div, avg}`, `c ∈ {1, -1, 2}`.
   - Seeds: exact `a_0 = 2` for rational steps (symbolic `x`); `a_0 = 2.0` for `arcosh`, `0.5` for all other non-rational unary ops (inside `(-1, 1)` so `arcsin`/`arccos`/`artanh` are defined at step 1).
2. **`S2_accum_range` (150 grid fillings + 2 hand-written candidates = 152 fillings):** Range accumulation `A_{n+1} = B(A_n, t_n)` for `n = 0, …, N-1` (`N = 24`, exact `Fraction`).
   - Accumulators: `B ∈ {add, sub, mul, div, avg}` (5).
   - Initial values: `a_0 ∈ {0, 1}` (2).
   - Term generators (15): `1`, `2`, `1/2^k`, `(-1/2)^k`, `2^k`, `1/k!`, `(-1)^k/k!`, `x^k/k!`, `1/(k+1)`, `(-1)^k/(k+1)`, `x^(k+1)/(k+1)`, `(-1)^k/(2k+1)`, `1/(k+1)^2`, `4(k+1)^2/(4(k+1)^2 - 1)`, `(-1)^k x^(2k+1)/(2k+1)` (evaluated at `x = 1/2` for parametric generators).
   - Hand-written (`origin = hand_written_candidate`, 2): `shadow.txt` p. 9 certified `e`-enclosure `[S_n, S_n + W_n]`, and Machin-style rational `π` series from the catalog recipe `4·(arctan(1/2) + arctan(1/3))`.
3. **`S3_coupled_2var` (49 fillings):** Two-variable coupled iteration `(a_{n+1}, b_{n+1}) = (B_1(a_n, b_n), B_2(a_n, b_n))`.
   - All `7 × 7 = 49` ordered pairs from `{add, sub, mul, div, avg, harm, geom}` starting at `(a_0, b_0) = (2, 1)` (exact `Fraction` for all 36 rational pairs; float64 for the 13 pairs involving `geom`).
4. **`S4_cont_frac` (60 fillings):** Continued-fraction / Möbius iteration `a_{n+1} = B_1(c_1, B_2(c_2, a_n))`.
   - `54` constant-coefficient fillings: `B_1 ∈ {add, sub, avg}`, `B_2 ∈ {div, mul}`, `c_1, c_2 ∈ {1, -1, 2}`, exact `Fraction` from `a_0 = 2`.
   - `6` parametric fillings: `B_1 ∈ {add, sub, avg}`, `B_2 = div`, `c_1 ∈ {1, 2}`, `c_2 = x` (tested at `x = 2`).
5. **`S5_newton_relax` (20 fillings):**
   - `S5a` (8 relaxation steps): `a_{n+1} = avg(a_n, g(a_n))` for `g(a) ∈ {div(x,a), div(1,a), div(2,a), inv(a), sqr(a), minus(a), half(a), sub(2,a)}` (exact `Fraction`).
   - `S5b` (12 Newton root-finders): `a_{n+1} = a_n - (h(a_n) - target)/h'(a_n)` for `h(a) = x` across the 10 smooth unary ops `{sqr, inv, exp, ln, sin, cos, tan, sinh, cosh, tanh}`, plus `sin(a) = 0` near `3` and `cos(a) = 0` near `3/2`.
6. **`S6_fixed_point` (20 fillings):** Fixed-point trajectory classification `fix(op)` for all 20 unary catalog operators up to 250 steps.

---

## 2. Outcome Counts (351 Total Fillings)

| Scheme | closed_form | periodic | convergent | divergent | refused | undetermined | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| `S1_iter_unary` | 24 | 11 | 6 | 3 | 5 | 1 | **50** |
| `S2_accum_range` | 82 | 5 | 52 | 11 | 0 | 2 | **152** |
| `S3_coupled_2var` | 8 | 0 | 6 | 19 | 2 | 14 | **49** |
| `S4_cont_frac` | 4 | 11 | 21 | 15 | 7 | 2 | **60** |
| `S5_newton_relax` | 3 | 0 | 16 | 1 | 0 | 0 | **20** |
| `S6_fixed_point` | 0 | 2 | 9 | 3 | 5 | 1 | **20** |
| **Total** | **121** | **29** | **110** | **52** | **19** | **20** | **351** |

**Evidence breakdown across all 351 fillings:**
- `proved_lean`: **76** fillings (every one names its exact theorem(s) in `OperatorMapRecursion.lean`)
- `exact_rational_symbolic`: **61** fillings (exact `Fraction` algebra/cycle detection, not individually duplicated in Lean)
- `numerical_only`: **214** fillings (finite-step numerical classification; **not proved**)

---

## 3. Recursive Routes from Weaker Bases (40 Total)

Every route below reaches a catalog operator, catalog constant, or beyond-catalog limit without using the target itself.

### 3.1 Lean-Proved Routes (16 routes)

| Origin | Scheme | Target | Weaker Base (`used_ops`) | Rule / Expression | Lean Theorem(s) |
|---|---|---|---|---|---|
| hand_written_candidate | `S5_newton_relax` | `inv` | `{mul, sub}` (+ const `2`) | Newton-Schulz `a·(2 - x·a)` (division-free!) | `newton_schulz_inv_error`, `newton_schulz_inv_tendsto` |
| hand_written_candidate | `S5_newton_relax` | `sqrt` | `{avg, div}` | Heron `avg(a, div(x, a))` (also via `Newton(sqr(a)=x)`) | `heron_sqrt_tendsto` |
| grid_over_hand_chosen_ingredients | `S3_coupled_2var` | `sqrt` | `{add, avg, div, inv, mul}` | Arithmetic-Harmonic Mean `(avg, harm)` → `√(a₀b₀)`, proved for `a₀ > 0`, `b₀ > 0` | `ahm_pos_and_prod`, `ahm_tendsto_sqrt` |
| hand_written_candidate | `S5_newton_relax` | `sqrt(2)` | `{avg, div}` | Heron at `x = 2` | `heron_sqrt2_tendsto` |
| mechanical_grid | `S4_cont_frac` | `sqrt(2)` | `{add, div}` | Pell CF `2 + 1/a → 1 + √2` (Lean proof from start `a₀ = 2` only) | `cf_silver_tendsto` |
| mechanical_grid | `S4_cont_frac` | `sqrt(5)` | `{add, div}` | Golden CF `1 + 1/a → (1 + √5)/2` (Lean proof from start `a₀ = 2` only) | `cf_golden_tendsto` |
| grid_over_hand_chosen_ingredients | `S2_accum_range` | `exp` | `{add, div, mul}` | `∑ x^k / k! → exp(x)` | `accum_exp_series_tendsto` |
| grid_over_hand_chosen_ingredients | `S2_accum_range` | `ln` | `{add, div, mul}` | Mercator `∑ x^(k+1)/(k+1) → -ln(1-x)` (`x=1/2 → ln 2`) | `accum_log_one_sub_tendsto`, `accum_log2_geom_tendsto` |
| grid_over_hand_chosen_ingredients | `S2_accum_range` | `e` | `{add, div}` | `∑ 1/k! → e` | `accum_e_series_tendsto` |
| grid_over_hand_chosen_ingredients | `S2_accum_range` | `inv(e)` | `{add, div, minus}` | `∑ (-1)^k / k! → 1/e` | `accum_inv_e_series_tendsto` |
| **hand_written_candidate** | `S2_accum_range` | `e` | `{add, div, sub}` | `shadow.txt` p. 9 certified enclosure `0 ≤ e - S_n ≤ W_n` (`S₂=5/2, W₂=2/9, S₂+W₂=49/18`) | `shadow_e_enclosure_all_n`, `shadow_e_enclosure_n2` |
| grid_over_hand_chosen_ingredients | `S3_coupled_2var` | `AGM` (beyond catalog) | `{avg, mul, sqrt}` | Gauss AGM `(avg, geom)` converges to a common limit, proved only for `0 < b₀ ≤ a₀` | `agm_bounds`, `agm_converges` |
| hand_written_candidate | `S5_newton_relax` | `1` (×2) | `{avg, div}`, `{avg, inv}` | `avg(a, 1/a) → 1` | `heron_one_tendsto` |
| hand_written_candidate | `S5_newton_relax` | `0` | `{avg, half}` | `avg(a, half(a)) = (3/4)^n a₀ → 0` | `relax_avg_half_closed`, `relax_avg_half_tendsto_zero` |

*(Note: Heron `avg(a, div(x, a))` appears twice in the 16 Lean-proved routes because it is discovered independently by `S5a` relaxation and `S5b` Newton for `sqr(a)=x`.)*

### 3.2 Exact Rational Symbolic Routes (2 routes, both `hand_written_candidate`)
- `avg(a, minus(a)) → 0` in 1 step from `{avg, minus}`.
- `avg(a, sub(2, a)) → 1` in 1 step from `{avg, sub}`.

### 3.3 Numerical-Only Routes (22 routes — NOT proved in Lean)
- **`pi` (6 routes):** Leibniz `∑ (-1)^k/(2k+1) → π/4`, Basel `∑ 1/(k+1)^2 → π²/6`, Wallis product `∏ 4(k+1)²/(4(k+1)²-1) → π/2`, Newton `sin(a)=0` near `3`, Newton `cos(a)=0` near `3/2`, and hand-added Machin-catalog series `4·(arctan(1/2)+arctan(1/3))`.
- **`arctan` (2 routes):** Gregory-Leibniz series `∑ (-1)^k x^(2k+1)/(2k+1)` from `{add, div, minus, mul}`; Newton for `tan(a)=x` from `{cos, mul, sqr, sub, tan}`.
- **`ln` / `ln(2)` (2 routes):** Alternating harmonic series `∑ (-1)^k/(k+1) → ln 2`; Newton for `exp(a)=x` from `{add, exp, minus, mul, sub}`.
- **`exp` (1 route):** Newton for `ln(a)=x` from `{add, ln, mul, sub}`.
- **Inverse trig & hyperbolic via Newton (7 routes):** `arcsin`, `arccos`, `arsinh`, `arcosh`, `artanh` from their forward operators + rational ops.
- **Parametric continued fractions for `sqrt` (2 routes):** `1 + x/a → (1 + √(1+4x))/2`, `2 + x/a → 1 + √(1+x)`.
- **Swapped coupled pairs & GHM (4 routes):** `(harm, avg) → √(a₀b₀)`, `(geom, avg) → AGM`, `(harm, geom)` & `(geom, harm) → GHM` (beyond catalog).

---

## 4. Notable Structural Findings

1. **Multiple routes to the same operator from strictly weaker bases:**
   - `sqrt` is reached purely from rational operators via **three distinct recursive schemes**: Heron relaxation (`{avg, div}`, proved), Arithmetic-Harmonic Mean (`{avg, inv}`, proved), and continued fractions (`{add, div}`, proved for `√2, √5`).
   - `inv` is reached **without division** via Newton-Schulz `a_{n+1} = a_n(2 - x a_n)` using only `{mul, sub}` and constant `2` (proved in Lean for all `|1 - x a_0| < 1`).
   - Stage 2 needed `{avg, div, mul, sub, exp, ln}` to reach 22/28 real operators. With recursion, `exp`, `ln`, and `sqrt` are all **proved in Lean** to be reachable from rational operators alone (`{add, sub, mul, div, avg}`).
2. **Exact Möbius period-3 cycles discovered mechanically:** `S4_cont_frac` finds `a ↦ 1 - 1/a` and `a ↦ -1 - 1/a`, both proved in Lean to have exact period 3 on `ℝ \ {0, ±1}`, whereas `a ↦ 2 - 1/a` from `a_0 = 2` has exact closed form `(n+2)/(n+1) → 1` (proved in Lean).
3. **Beyond the 36-tag catalog:** Coupled iteration `(avg, geom)` produces Gauss's Arithmetic-Geometric Mean (convergence proved in Lean), which equals `π / (2 K(k))` — a non-elementary elliptic integral outside the 36-tag elementary catalog.
4. **Honest `undetermined` cases (20):** Iterated `tan(a)` (chaotic with dense poles), elliptic Möbius maps `avg(±1, div(-1, a))` (complex fixed points), and 14 non-trivial coupled rational/geometric pairs remain honestly marked `undetermined` within the step budget.

---

## 5. Lean 4 Verification & Automated Check

- **Lean file:** `OperatorMapRecursion.lean` (**51 theorems**, 0 `sorry`, 0 `native_decide`, 0 custom axioms).
- **Automated checker:** `verify_recursion_map.py` verifies that:
  1. `OperatorMapRecursion.lean` has zero `sorry`, `native_decide`, or `axiom`.
  2. Every `proved_lean` row across `recursion_fillings.csv`, `recursion_routes.csv`, and `recursion_map.json` (92 rows total, referencing 46 distinct theorems) names an existing theorem, and no non-`proved_lean` row names one.
  3. Compiling a fresh Lean driver with `#check` and `#print axioms` on all 51 theorems succeeds and reports only standard axioms `{Classical.choice, Quot.sound, propext}`.

---

## 6. Limitations

- **Bounded grammar:** The 6 schemes cover 1-step unary, 1-step range fold over 15 declared term generators, 2-variable coupled pairs over 7 binary ops, 2-op Möbius continued fractions, and 1-step Newton/relaxation. Deeper multi-step recurrences (e.g., 2nd-order linear recurrences, Padé approximants, Borwein quartic `π`, or general ODE integrators) are outside this boundary.
- **Seed dependence:** Trajectory classifications for `S1`–`S6` are evaluated at declared deterministic test seeds; non-rational routes labeled `numerical_only` (including `π` series and transcendental Newton steps) are not proved in Lean and depend on starting in the basin of attraction.
- **Stopping policy:** As noted in `shadow.txt` pp. 9–11, recursive rules and certified enclosures (like `shadow_e_enclosure_all_n`) establish exact bounds for all `n`, but an autonomous stopping policy that chooses `n` from a target width is still external to the bare DTBR word grammar.

---

## 7. Output Files

- `OperatorMapRecursion.lean` — 51 Lean 4 theorems (all compiled & axiom-checked).
- `enumerate_recursion.py` — deterministic generator of the CSV/JSON outputs, with provenance labels.
- `verify_recursion_map.py` — automated theorem-existence and axiom checker.
- `compile.sh` — standalone Lean compiler wrapper using local `oleans/`.
- `recursion_fillings.csv` — all 351 classified fillings.
- `recursion_routes.csv` — all 40 routes from weaker bases.
- `recursion_map.json` — schema v3.0 master JSON compatible with `operator_map.json`.
- `RECURSION.md` — this report.
- `recursion_routes.svg` — schematic diagram of recursive routes from the rational core.
