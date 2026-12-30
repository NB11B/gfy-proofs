# DTBR Operator Map (Stages 1, 2, and 3 — Pillar 1)

**Date:** 2026-12-30  
**Scope:**
- **Stage 1:** The 9 purely rational catalog operators and every fixed-size wiring up to size 2 with 100% exact symbolic equivalence.
- **Stage 2 (audited):** The full 36-tag Shadow Grammar catalog (`shadow.txt`, pp. 20–22): all 20 unary and 8 binary real recipes plus the 6 constants (2 ports), with strict evidence labeling and an automated `lean_theorem` audit on every `proved_lean` edge.
- **Stage 3 (Pillar 1 — Antichain Longer-Route Enumeration & Minimal Generating Sets):** Bottom-up enumeration with **full antichain pruning** (minimal dependency sets), catalog constant provenance (`e ← exp`, `pi ← arctan`, `-1 ← minus`), zero per-target route cap, catalog-recipe rediscovery audit, minimal generating sets over the recorded routes (strictly separating **strict** vs. **domain-restricted** routes), and Lean 4 theorems for routes and real domain matches. *(Repetition/recursion rules are out of scope here and handled separately.)*

**Status:** Complete for Stages 1, 2 (audited), and 3 Pillar 1. **96 theorems** proved in Lean 4 (`OperatorMap.lean`: 21; `OperatorMapStage2.lean`: 41; `OperatorMapStage3.lean`: 22; `OperatorMapDomains.lean`: 12) with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Stage 1 — Rational Core (9 Operators, Size ≤ 2, 100% Exact Symbolic)

- **Pool:** 4 unary (`inv`, `half`, `minus`, `sqr`) and 5 binary (`add`, `sub`, `mul`, `div`, `avg`).
- **Exact symbolic equivalence (zero sampling):** cross-multiplication in ℚ[x, y] for values; exact factorization of intermediate denominators into subsets of `{x=0, y=0, x+y=0, x-y=0}` (or `ALL`) for strict refusal equivalence (proved in Lean: `refusalLocus_eq_iff`).
- **Counts:** **43** wiring templates (11 unary, 32 binary), **15** specialization edges, **639** fillings → **194** strict behaviors, **179** value-only classes, **11** refusal-split value classes, **75** catalog rebuild edges (63 strict, 12 value-only).
- **Structure:** Two groups at size ≤ 2 — Additive/Averaging (`add, sub, minus, avg, half`) and Multiplicative/Reciprocal (`mul, div, inv, sqr`), with cross-group links only via trivial zero/identity padding.
- **Minimal generating sets (exhaustive over all 2⁹ = 512 subsets):** size **4** under strict equivalence (`{avg, div, mul, sub}`, `{avg, inv, mul, sub}`, `{div, half, mul, sub}`, `{half, inv, mul, sub}`); size **3** under value-where-defined equivalence (`{avg, div, sub}`, `{div, half, sub}`).
- **Behaviors depending on each operator:** `div` 76, `sub` 65, `add` 34, `avg` 34, `inv` 26, `mul` 26, `half` 12, `minus` 9, `sqr` 9.

---

## 2. Stage 2 — Full 36-Tag Catalog (Audited Labels)

- **Pool (36 tags):** 20 unary real recipes, 8 binary real recipes, 6 constants (`1`, `-1`, `2`, `e`, `pi`, plus complex-only `i` in metadata), and 2 ports (`x`, `y`).
- **Size bound:** Exhaustive enumeration of all **43 size-≤-2 templates** across all 28 operators (**2,912 fillings**) plus Stage-2 catalog lowerings and `exp`/`ln` bridges (**146 recorded edges**).
- **Part-0 Label Audit (verified by `audit_stage2_edges.py`):**
  - Added `OperatorMapStage2.artanh_tanh_eq_id` (`artanh(tanh x) = x`) plus 5 inverse/symmetry theorems (`arcsin_sin_eq_id`, `arccos_cos_eq_id`, `arctan_tan_eq_id`, `arcosh_cosh_eq_id`, `sqr_minus_eq_sqr`).
  - Relabeled `exp`/`ln` bridges (`exp_ln_bridge_add`, `exp_ln_bridge_mul`) from `catalog_lowering` to `source_kind = proved_bridge`.
  - Added a `lean_theorem` column to `stage2_rebuild_edges.csv`: **46 / 46** `proved_lean` edges verified against Lean sources, **33 / 33** `LEAN_PROVED_SIZE2` keys matched, **0 missing theorems, 0 stale entries**.
- **Audited Stage-2 edge counts:** `proved_lean` **46**, `exact_symbolic_stage1` **61**, `catalog_recipe` **6**, `numerical_grid` **33**.
- **Closure clarifications:** The Stage-2 seed `{avg, div, mul, sub, exp, ln}` was **chosen**, not shown minimal, and its reported closures **mix edge kinds** (`strict`, `value_only`, `domain_guarded`): **21 / 28** real ops from `{avg, div, mul, sub, exp, ln}` (missing `arccos, arcsin, arctan, cos, sigma, sin, tan`), **24 / 28** adding `{sin, cos}`, and **28 / 28** over the complex catalog (+ `i`, `IM`).

---

## 3. Stage 3 (Pillar 1) — Antichain Longer-Route Enumeration & Minimal Generating Sets

### 3.1 Declared Boundary, Antichain Pruning, and Constant Provenance
Implemented in `stage3/enum_longer_routes.py` (runtime **8.12 s**: 3.65 s unary + 4.47 s binary):
- **Constant provenance (`shadow.txt` C.1):**
  - `e := exp(1)` depends on `{exp}`.
  - `pi := 4·(arctan(1/2) + arctan(1/3))` is charged only to `{arctan}` in the main analysis. Expanding this recipe also requires arithmetic: a direct expansion uses `div` (for 1/2 and 1/3), `add`, and `mul` (for scaling by 4). A sensitivity check that additionally charges `{add, div, mul}` to every recorded route using `pi` leaves all six minimum sizes unchanged. This check does not rerun the enumeration with those extra charges.
  - `-1 := NEG(1)` depends on `{minus}`, and this dependency is included **before** antichain pruning. `1` is the declared unit; `2 = D(1)` uses the catalog's doubling operation, which is outside the 28 enumerated operators, and is treated as available.
  - Every expression carries `dep_ops = used_ops ∪ const_source_ops`; a route is recorded only when `target ∉ dep_ops`.
- **Antichain pruning:**
  - Observational grids: `G1` (13 unary points, including `π/2`) and `G2` (36 binary pairs: `6 × 6` from `(-1.3, 0.0, 0.35, 0.7, 1.0, 2.3)`).
  - For each observational signature, the search retains minimal `dep_ops` sets. A candidate is pruned if an earlier expression with the same rounded grid signature has a subset of its dependencies.
- **Scope and limitations:**
  - At sizes **1, 2, 3**, the search evaluates every combination of surviving representatives, subject to the skips below. It is **not exhaustive over all syntactic expressions**. Antichain pruning keeps one representative per retained dependency set; constant-only combinations are skipped from size 2 onward; expressions defined at fewer than two grid points are discarded.
  - **Unary search** (leaves `{x, 1, -1, 2, e, pi}`): 408 / 11,296 / 990,080 expressions evaluated; 231 / 6,512 representatives kept at sizes 1–2. There is no size-4 unary pass.
  - **Binary search** (leaves `{x, y, 1, -1, 2, e}`): 408 / 19,292 / 509,576 expressions evaluated; 238 / 11,245 representatives kept at sizes 1–2. Size 3 requires both `x` and `y`.
  - The separate size-4 binary family `u1(b1(u2(x), u3(y)))` evaluates all `20 × 8 × 20 × 20 = 64,000` expressions of that form without pruning.
  - Target matching uses a numerical prefilter: the unary search probes `x = 0.6`, falling back to `x = 1.5`; the binary search probes only `(0.35, 2.3)`. A partial match can therefore be missed if that probe is undefined or outside the filter range.
  - There is no fixed cap on recorded routes per target. The CSV keeps one representative for each minimal dependency set found, dropping a domain-restricted route when a strict route with a subset of its dependencies exists. It contains **131 routes** (100 unary, 31 binary; 94 grid-strict, 37 domain-restricted) across **27 / 28** operators. The previous pass recorded 114 routes: 100 remain, 14 were removed, and 31 were added. The previous CSV is preserved as `stage3/previous_routes_114.csv`.

#### Numerical checks
The previous grid labeled `tan = div(sin(x), cos(x))` as `value_only` because `cos(fl(π/2))` is a nonzero floating-point residue (about `6.12 × 10⁻¹⁷`), so the computed quotient was defined while `tan` refused. The search now sets `sin`, `cos`, and `tan` results with absolute value below `10⁻¹²` to zero, with the same zero test used for tangent poles. This is a numerical heuristic, not a proof.

`stage3/scan_numerical_artifacts.py` rescans previous and current routes on the search grid and on additional points, including negative and higher multiples of `π/2`, and writes `stage3/numerical_audit.json`. Among the previous 114 routes, the correction changed three classifications:
- `tan = div(sin(x), cos(x))`: `value_only` → `strict`, now with a Lean domain proof.
- `sqr = pow(hypot(x, sin(pi)), 2)` and `sqr = pow(hypot(x, tan(pi)), 2)`: previously labeled `strict`. With the trigonometric residues snapped to zero, both refuse at `x = 0`, where `sqr(0) = 0`. Both dropped out of the retained routes because other `sqr` routes dominate them.
All 131 current labels agree with the corrected grid, and the additional-point scan found no value disagreements or further domain disagreements for current routes labeled `strict`.

### 3.2 Stage-3 Routes and Domain-Match Theorems (`OperatorMapStage3.lean`, 22 Theorems)
Some entries below are trivial or definitional. `half_via_div_two` states only `x / 2 = x / 2`; it records the interpretation of halving as division by 2 and does not formalize a separate halving operator. The value equality in `sigma_via_inv_add_exp_minus` holds by definition of `opSigma`; the theorem also proves that the denominator is nonzero. `inv_via_div_one` likewise repeats the domain condition `x ≠ 0 ↔ x ≠ 0`. The remaining entries state a value identity and, where an intermediate operator is partial, the relevant domain conditions. The CSV now links `cosh = hypot(1, sinh(x))` and `avg = sub(x, half(sub(x, y)))` to their theorems.

| Target | Route | Real Domain Match Proved in Lean | Lean Theorem (`OperatorMapStage3.*`) |
|---|---|---|---|
| `sigma` | `inv(add(1, exp(minus(x))))` | `1 + exp(-x) ≠ 0` on ℝ; value equality is definitional | `sigma_via_inv_add_exp_minus` *(catalog recipe)* |
| `sigma` | `avg(1, tanh(half(x)))` | total on ℝ | `sigma_via_avg_tanh_half` |
| `ln` | `logx(exp(1), x)` (`Real.logb`) | `logxDom (exp 1) x ↔ 0 < x` | `ln_via_logx_exp_one` + `..._dom` |
| `div` | `logx(exp(y), exp(x))` (`Real.logb`) | `logxDom (exp y) (exp x) ↔ y ≠ 0` | `div_via_logx_exp` + `..._dom` |
| `inv` | `div(1, x)` | `x ≠ 0 ↔ x ≠ 0` | `inv_via_div_one` |
| `half` | `div(x, 2)` | total on ℝ; trivial equality `x / 2 = x / 2` | `half_via_div_two` |
| `minus` | `ln(inv(exp(x)))` | `exp x ≠ 0 ∧ 0 < (exp x)⁻¹` on ℝ | `minus_via_ln_inv_exp` |
| `sub` | `ln(div(exp(x), exp(y)))` | `exp y ≠ 0 ∧ 0 < exp x / exp y` on ℝ² | `sub_via_ln_div_exp` |
| `mul` | `ln(pow(exp(x), y))` | `0 < exp x ∧ 0 < (exp x)^y` on ℝ² | `mul_via_ln_pow_exp` |
| `avg` | `sub(x, half(sub(x, y)))` | total on ℝ² | `avg_via_sub_half_sub` |
| `cosh` | `hypot(1, sinh(x))` | total on ℝ | `cosh_via_hypot_sinh` |
| `exp` | `add(sinh(x), cosh(x))` | total on ℝ | `exp_via_add_sinh_cosh` |
| `sin` | `cos(sub(arcsin(1), x))` | total on ℝ *(no `pi` needed!)* | `sin_via_cos_sub_arcsin_one` |
| `cos` | `sin(add(x, arcsin(1)))` | total on ℝ *(no `pi` needed!)* | `cos_via_sin_add_arcsin_one` |
| `arccos` | `sub(arcsin(1), arcsin(x))` | `unitClosed 1 ∧ unitClosed x ↔ unitClosed x` | `arccos_via_sub_arcsin_one` |
| `arctan` | `arcsin(div(x, hypot(x, 1)))` | `hypot x 1 ≠ 0 ∧ unitClosed (x / hypot x 1)` on ℝ | `arctan_via_arcsin_div_hypot` |
| `sinh` | `tan(arcsin(tanh(x)))` | `unitClosed (tanh x) ∧ tanDom (arcsin (tanh x))` on ℝ | `sinh_via_tan_arcsin_tanh` |
| `arsinh` | `artanh(sin(arctan(x)))` | `unitOpen (sin (arctan x))` on ℝ | `arsinh_via_artanh_sin_arctan` |
| `artanh` | `arsinh(tan(arcsin(x)))` | `(unitClosed x ∧ tanDom (arcsin x)) ↔ unitOpen x` | `artanh_via_arsinh_tan_arcsin` + `..._dom` |

### 3.3 Catalog Recipe Rediscovery Audit (13 Stage-2 Proved Real Recipes & Bridges)
All 8 of these 13 checked recipes and bridges that have size ≤ 4 were recovered. The previous single-representative search had missed four of them. This observation applies only to these 13 checked expressions; no claim is made that pruning preserves every other syntactic route:
- **Exact rediscoveries (8 / 13 — all 8 recipes of size ≤ 4):**
  - `sqrt = exp(half(ln(x)))`, `tan = div(sin(x), cos(x))`, `tanh = div(sinh(x), cosh(x))`, `logx = div(ln(y), ln(x))`, `pow = exp(mul(y, ln(x)))`, `hypot = sqrt(add(sqr(x), sqr(y)))`, `add = ln(mul(exp(x), exp(y)))`, `mul = exp(add(ln(x), ln(y)))`.
- **Shorter alternatives found (4 / 13 — all 4 size-5 recipes):**
  - `sinh`, `cosh`, `arsinh`, `artanh` have size-5 catalog recipes (beyond our size-3 unary bound), and the search found shorter size-2/3 alternatives for all four (e.g. `cosh = hypot(1, sinh(x))`, `sinh = tan(arcsin(tanh(x)))`, `arsinh = ln(add(x, hypot(x, 1)))`, `artanh = arsinh(tan(arcsin(x)))`).
- **Missed at the declared boundary (1 / 13):**
  - `arcosh`: its catalog recipe `ln(add(x, mul(sqrt(sub(x,1)), sqrt(add(x,1)))))` has **size 7**, beyond the size-3 unary bound.

#### Domain proofs for Stage-2 catalog recipes
`OperatorMapDomains.lean` defines optional real evaluation in which every intermediate refusal propagates. For each of the 11 Stage-2 recipes previously admitted to strict regimes, it proves that the recipe and the target return the **same optional value for every real input**. These are named `OperatorMapDomains.<Stage-2 theorem name>_strict`.

This includes `artanh = half(ln(div(add(1, x), sub(1, x))))`. A review suggested that `(1 + x) / (1 - x)` is positive for `|x| > 1`, but the sign is the opposite: the ratio is negative for all `|x| > 1`, zero at `x = -1`, and undefined at `x = 1`. For example, `x = 2` gives `-3` and `x = -2` gives `-1/3`. Because the real logarithm refuses nonpositive arguments, the recipe itself accepts exactly `-1 < x < 1`. Lean proves this in `artanh_recipe_domain` and `artanh_via_half_ln_strict`, so the edge remains strict without an added guard. The Stage-2 CSV retains the original `domain_guarded` label for these catalog edges; Stage-3 analysis treats a catalog edge as strict only if it has one of these domain proofs.

The domains proved here are mathematical real domains. Floating-point overflow and other numerical cutoffs are not part of these proofs.

### 3.4 Minimal Generating Sets Over the Recorded Routes (Strict vs. Domain-Restricted)
Computed by exact branch-and-bound with full backward cones (`stage3/analyze_stage3.py`), enforcing `e ← {exp}`, `pi ← {arctan}`, and `-1 ← {minus}`. All sizes below are **minimal over the recorded routes only** (not claimed globally minimal over arbitrary expressions):

| Regime | Allowed Recorded Routes | Equivalence | Min Size | Example Minimal Generating Set |
|---|---|---|---:|---|
| **S1** | Stage 2 `proved_lean` only | **Strict** (exact real domain) | **13** | `{arccos, arcsin, arctan, avg, cos, div, exp, ln, minus, mul, sigma, sin, sqrt}` |
| **S2** | Stage 2 `proved_lean` only | All equiv. (incl. domain-restricted) | **11** | `{arccos, arcsin, arctan, avg, cos, div, exp, ln, minus, sigma, sin}` |
| **S3** | Stages 2 + 3 `proved_lean` only | **Strict** (exact real domain) | **6** | `{arcsin, exp, logx, mul, sin, sqrt}` *(or `cos` for `sin`, `pow` for `mul`)* |
| **S4** | Stages 2 + 3 `proved_lean`, `exact_symbolic_stage1`, `numerical_grid` | **Strict** (exact real domain) | **6** | `{arcsin, exp, logx, mul, sin, sqrt}` *(matches S3!)* |
| **D1** | Stages 2 + 3 `proved_lean` only | All equiv. (incl. domain-restricted) | **4** | `{arcsin, exp, logx, sin}` *(or `cos` for `sin`)* |
| **D2** | Stages 2 + 3 `proved_lean`, `exact_symbolic_stage1`, `numerical_grid` | All equiv. (incl. domain-restricted) | **4** | `{arcsin, exp, logx, sin}` *(matches D1!)* |

- S1, S2, S3, and D1 exclude `exact_symbolic_stage1` edges as well as `numerical_grid` edges. None of these regimes includes the complex-chart catalog recipes. Adding the symbolic and numerical edges does not reduce the minimum sizes found here.
- **Why Stage-2 regimes S1/S2 need `minus` (or `sub`):** In Stage 2 without constants, `{avg, div, exp, ln}` (plus `mul` in S1) generates `inv, sqr, mul, add, logx, pow`, all of which preserve positivity on `(0, ∞)` and cannot negate or subtract; without `sub`, Stage 1 also cannot form `half = avg(sub(x, x), x)`. Adding `minus` (or `sub`) breaks that positivity barrier (`sub(x, y) = add(x, minus(y))`, then `half`, then all hyperbolic/inverse-hyperbolic/sqrt/hypot recipes). In Stage 3, `minus(x) = ln(inv(exp(x)))` and `sub(x, y) = ln(div(exp(x), exp(y)))` break that barrier strictly using only `{exp, logx}` and `1`.

### 3.5 Recorded Lean-only Derivations
Also saved in `stage3/derivations.csv` and `stage3/stage3_analysis.json`. Each step uses only seed operators or operators derived earlier. `OperatorMap` theorems formalize optional operations over `ℚ`; the other operator-map Lean files use `ℝ`.

**S3 seed:** `{arcsin, exp, logx, mul, sin, sqrt}`

| Step | Target | Expression | Equivalence | Lean theorem |
|---:|---|---|---|---|
| 1 | `sqr` | `mul(x, x)` | strict | `OperatorMap.strict_basis_sqr` |
| 2 | `ln` | `logx(e, x)` | strict | `OperatorMapStage3.ln_via_logx_exp_one` |
| 3 | `div` | `logx(exp(y), exp(x))` | strict | `OperatorMapStage3.div_via_logx_exp` |
| 4 | `sub` | `ln(div(exp(x), exp(y)))` | strict | `OperatorMapStage3.sub_via_ln_div_exp` |
| 5 | `arccos` | `sub(arcsin(1), arcsin(x))` | strict | `OperatorMapStage3.arccos_via_sub_arcsin_one` |
| 6 | `pow` | `exp(mul(y, ln(x)))` | strict | `OperatorMapStage2.pow_via_exp_mul_ln`; `OperatorMapDomains.pow_via_exp_mul_ln_strict` |
| 7 | `add` | `ln(mul(exp(x), exp(y)))` | strict | `OperatorMapStage2.exp_ln_bridge_add`; `OperatorMapDomains.exp_ln_bridge_add_strict` |
| 8 | `hypot` | `sqrt(add(sqr(x), sqr(y)))` | strict | `OperatorMapStage2.hypot_via_sqrt_add_sqr`; `OperatorMapDomains.hypot_via_sqrt_add_sqr_strict` |
| 9 | `arsinh` | `ln(add(x, sqrt(add(sqr(x), 1))))` | strict | `OperatorMapStage2.arsinh_via_ln_sqrt`; `OperatorMapDomains.arsinh_via_ln_sqrt_strict` |
| 10 | `arcosh` | `ln(add(x, mul(sqrt(sub(x,1)), sqrt(add(x,1)))))` | strict | `OperatorMapStage2.arcosh_via_ln_sqrt`; `OperatorMapDomains.arcosh_via_ln_sqrt_strict` |
| 11 | `inv` | `div(1, x)` | strict | `OperatorMapStage3.inv_via_div_one` |
| 12 | `half` | `div(x, 2)` | strict | `OperatorMapStage3.half_via_div_two` |
| 13 | `avg` | `half(add(x, y))` | strict | `OperatorMap.strict_rebuild_avg` |
| 14 | `minus` | `ln(inv(exp(x)))` | strict | `OperatorMapStage3.minus_via_ln_inv_exp` |
| 15 | `cos` | `sin(add(x, arcsin(1)))` | strict | `OperatorMapStage3.cos_via_sin_add_arcsin_one` |
| 16 | `sigma` | `inv(add(1, exp(minus(x))))` | strict | `OperatorMapStage3.sigma_via_inv_add_exp_minus` |
| 17 | `arctan` | `arcsin(div(x, hypot(x, 1)))` | strict | `OperatorMapStage3.arctan_via_arcsin_div_hypot` |
| 18 | `tan` | `div(sin(x), cos(x))` | strict | `OperatorMapStage2.tan_via_div_sin_cos`; `OperatorMapDomains.tan_via_div_sin_cos_strict` |
| 19 | `sinh` | `half(sub(exp(x), exp(minus(x))))` | strict | `OperatorMapStage2.sinh_via_exp`; `OperatorMapDomains.sinh_via_exp_strict` |
| 20 | `cosh` | `half(add(exp(x), exp(minus(x))))` | strict | `OperatorMapStage2.cosh_via_exp`; `OperatorMapDomains.cosh_via_exp_strict` |
| 21 | `artanh` | `half(ln(div(add(1, x), sub(1, x))))` | strict | `OperatorMapStage2.artanh_via_half_ln`; `OperatorMapDomains.artanh_via_half_ln_strict` |
| 22 | `tanh` | `div(sinh(x), cosh(x))` | strict | `OperatorMapStage2.tanh_via_div_sinh_cosh`; `OperatorMapDomains.tanh_via_div_sinh_cosh_strict` |

**D1 seed:** `{arcsin, exp, logx, sin}`

| Step | Target | Expression | Equivalence | Lean theorem |
|---:|---|---|---|---|
| 1 | `ln` | `logx(e, x)` | strict | `OperatorMapStage3.ln_via_logx_exp_one` |
| 2 | `div` | `logx(exp(y), exp(x))` | strict | `OperatorMapStage3.div_via_logx_exp` |
| 3 | `sub` | `ln(div(exp(x), exp(y)))` | strict | `OperatorMapStage3.sub_via_ln_div_exp` |
| 4 | `arccos` | `sub(arcsin(1), arcsin(x))` | strict | `OperatorMapStage3.arccos_via_sub_arcsin_one` |
| 5 | `inv` | `div(1, x)` | strict | `OperatorMapStage3.inv_via_div_one` |
| 6 | `half` | `div(x, 2)` | strict | `OperatorMapStage3.half_via_div_two` |
| 7 | `sqr` | `div(x, inv(x))` | domain-restricted | `OperatorMap.refusal_split_sqr` |
| 8 | `mul` | `div(x, inv(y))` | domain-restricted | `OperatorMap.value_only_rebuild_mul` |
| 9 | `minus` | `ln(inv(exp(x)))` | strict | `OperatorMapStage3.minus_via_ln_inv_exp` |
| 10 | `add` | `sub(x, minus(y))` | strict | `OperatorMap.strict_basis_add` |
| 11 | `sqrt` | `exp(half(ln(x)))` | domain-restricted | `OperatorMapStage2.sqrt_via_exp_half_ln` |
| 12 | `cos` | `sin(add(x, arcsin(1)))` | strict | `OperatorMapStage3.cos_via_sin_add_arcsin_one` |
| 13 | `avg` | `sub(x, half(sub(x, y)))` | strict | `OperatorMapStage3.avg_via_sub_half_sub` |
| 14 | `sigma` | `inv(add(1, exp(minus(x))))` | strict | `OperatorMapStage3.sigma_via_inv_add_exp_minus` |
| 15 | `pow` | `exp(mul(y, ln(x)))` | strict | `OperatorMapStage2.pow_via_exp_mul_ln`; `OperatorMapDomains.pow_via_exp_mul_ln_strict` |
| 16 | `tan` | `div(sin(x), cos(x))` | strict | `OperatorMapStage2.tan_via_div_sin_cos`; `OperatorMapDomains.tan_via_div_sin_cos_strict` |
| 17 | `hypot` | `sqrt(add(sqr(x), sqr(y)))` | strict | `OperatorMapStage2.hypot_via_sqrt_add_sqr`; `OperatorMapDomains.hypot_via_sqrt_add_sqr_strict` |
| 18 | `sinh` | `half(sub(exp(x), exp(minus(x))))` | strict | `OperatorMapStage2.sinh_via_exp`; `OperatorMapDomains.sinh_via_exp_strict` |
| 19 | `cosh` | `half(add(exp(x), exp(minus(x))))` | strict | `OperatorMapStage2.cosh_via_exp`; `OperatorMapDomains.cosh_via_exp_strict` |
| 20 | `arsinh` | `ln(add(x, sqrt(add(sqr(x), 1))))` | strict | `OperatorMapStage2.arsinh_via_ln_sqrt`; `OperatorMapDomains.arsinh_via_ln_sqrt_strict` |
| 21 | `artanh` | `half(ln(div(add(1, x), sub(1, x))))` | strict | `OperatorMapStage2.artanh_via_half_ln`; `OperatorMapDomains.artanh_via_half_ln_strict` |
| 22 | `arcosh` | `ln(add(x, mul(sqrt(sub(x,1)), sqrt(add(x,1)))))` | strict | `OperatorMapStage2.arcosh_via_ln_sqrt`; `OperatorMapDomains.arcosh_via_ln_sqrt_strict` |
| 23 | `arctan` | `arcsin(div(x, hypot(x, 1)))` | strict | `OperatorMapStage3.arctan_via_arcsin_div_hypot` |
| 24 | `tanh` | `div(sinh(x), cosh(x))` | strict | `OperatorMapStage2.tanh_via_div_sinh_cosh`; `OperatorMapDomains.tanh_via_div_sinh_cosh_strict` |

---

## 4. Lean 4 Coverage Summary

| Lean file | Theorems | Sorry | Axioms | Scope |
|---|---:|---:|---|---|
| `OperatorMap.lean` | 21 | 0 | `propext, Classical.choice, Quot.sound` | Stage 1 exact rational core |
| `OperatorMapStage2.lean` | 41 | 0 | `propext, Classical.choice, Quot.sound` | Stage 2 inverse pairs, real catalog lowerings, `exp`/`ln` bridges, symmetries |
| `OperatorMapStage3.lean` | 22 | 0 | `propext, Classical.choice, Quot.sound` | Catalog `sigma` recipe + Stage-3 generating-set & Gudermannian routes with explicit domain-match proofs (`Real.logb`, `logxDom`, `unitClosed`, `unitOpen`, `tanDom`) |
| `OperatorMapDomains.lean` | 12 | 0 | `propext, Classical.choice, Quot.sound` | Optional-value equality, including refusals, for 11 Stage-2 catalog recipes and bridges; domain characterization for the artanh recipe |
| **Total** | **96** | **0** | Standard only | — |

---

## 5. Figures & Data Files
- `operator_rebuilds.png`, `full_catalog_map.png`, `stage3/stage3_operator_map.png`
- `stage2_rebuild_edges.csv`, `audit_stage2_edges.py` — runs the Stage-2 audit and then `stage3/audit_stage3.py`, which checks dependencies, theorem links, domain statements, derivations, numerical classifications, Lean compilation, and axioms. Use `--stage2-only` for only the Stage-2 audit.
- `stage3/enum_longer_routes.py`, `stage3/analyze_stage3.py`, `stage3/make_stage3_figure.py`
- `stage3/longer_routes.csv`, `stage3/longer_routes_summary.json`, `stage3/stage3_analysis.json`, `stage3/derivations.csv`
- `stage3/scan_numerical_artifacts.py`, `stage3/numerical_audit.json`, `stage3/previous_routes_114.csv`, `stage3/audit_stage3.py`

To reproduce Stage 3: run `stage3/enum_longer_routes.py`, `stage3/analyze_stage3.py`, `stage3/scan_numerical_artifacts.py`, `stage3/make_stage3_figure.py`, and then `audit_stage2_edges.py`.
