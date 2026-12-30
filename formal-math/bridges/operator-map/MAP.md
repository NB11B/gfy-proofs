# DTBR Operator Map (Stages 1 and 2)

**Date:** 2026-12-30  
**Scope:** Stage 1 covers the 9 purely rational catalog operators and every fixed-size wiring up to size 2 with 100% exact symbolic equivalence. Stage 2 extends the map to the full 36-tag Shadow Grammar catalog (`shadow.txt`, pp. 20–22): all 20 unary and 8 binary real recipes plus the 6 constants (2 ports), with strict 3-tier evidence labeling.  
**Status:** Complete; 56 theorems proved in Lean 4 (`OperatorMap.lean`: 21; `OperatorMapStage2.lean`: 35) with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Stage 1 — Rational Core (9 Operators, Size ≤ 2, 100% Exact Symbolic)

### 1.1 Boundary & Equivalence Method (Grok Bot's Choices)
- **Pool:** 4 unary (`inv`, `half`, `minus`, `sqr`) and 5 binary (`add`, `sub`, `mul`, `div`, `avg`).
- **Wiring grammar:** All finite expression trees of size 1 or 2 (counting operator nodes) with input leaves (`x` for unary output; both `x` and `y` required syntactically for binary output) and typed operator holes `u1, u2` / `b1, b2` (hole reuse allowed; no constant holes).
- **Exact symbolic equivalence (zero sampling):**
  - *Value where both are defined:* exact cross-multiplication `P₁ · Q₂ = P₂ · Q₁` in ℚ[x, y].
  - *Strict equivalence (same value and same refusals):* every intermediate denominator at size ≤ 2 factors completely (verified by assertion on all 639 fillings) into nonzero scalars and a subset of 4 irreducible guard lines `{x=0, y=0, x+y=0, x-y=0}` (or `ALL`). Two guard subsets have the same refusal locus in ℚ × ℚ iff they are the exact same subset (proved in Lean: `refusalLocus_eq_iff`).

### 1.2 Stage-1 Exact Counts
- **43 wiring templates** (11 unary, 32 binary) — all 43 pairwise distinct; **15** hole-identification specialization edges.
- **639 concrete fillings** → **194 distinct strict behaviors** (44 unary, 150 binary) and **179 distinct value-only classes** (41 unary, 138 binary); **11 value classes split by refusal domain**.
- **75 catalog rebuild edges** (63 strict, 12 value-only).

### 1.3 Stage-1 Structural Findings
- **Two groups (with padded cross-group rebuilds):** Genuine size-≤-2 rebuilds organize the 9 rational operators into two groups — an **Additive / Averaging group** (`add`, `sub`, `minus`, `avg`, `half`, all total) and a **Multiplicative / Reciprocal group** (`mul`, `div`, `inv`, `sqr`, mixed total/partial). Cross-group links at size ≤ 2 occur only via trivial zero/identity padding (e.g., `avg(x, x) = x`, `sub(x, x) = 0`).
- **Minimal generating sets (exhaustive over all 2⁹ = 512 subsets):**
  - *Strict refusal equivalence:* `mul` is the only operator not rebuildable at size ≤ 2 from the other 8. Minimal transitive-closure bases have **size 4** (`{avg, div, mul, sub}`, `{avg, inv, mul, sub}`, `{div, half, mul, sub}`, `{half, inv, mul, sub}`); minimal 1-step bases have **size 5** (8 sets).
  - *Value-where-defined equivalence:* all 9 operators are rebuildable at size ≤ 2 (`mul` via `div(x, inv(y))`, refusing `y=0`). Minimal transitive-closure bases drop to **size 3**: `{avg, div, sub}` and `{div, half, sub}`.
- **Behaviors that depend on each operator** (strict behaviors that vanish if that single operator is removed): `div` 76, `sub` 65, `add` 34, `avg` 34, `inv` 26, `mul` 26, `half` 12, `minus` 9, `sqr` 9.

---

## 2. Stage 2 — Full 36-Tag Catalog (Real Main Map + Complex Chart Notes)

### 2.1 Boundary, Domain, and Evidence Levels (Grok Bot's Choices)
- **Pool (all 36 tags):**
  - **20 unary real recipes:** `inv`, `half`, `minus`, `sqr`, `exp`, `ln` (x>0), `sqrt` (x≥0), `sigma`, `sin`, `cos`, `tan` (cos x≠0), `arcsin` (-1≤x≤1), `arccos` (-1≤x≤1), `arctan`, `sinh`, `cosh`, `tanh`, `arsinh`, `arcosh` (x≥1), `artanh` (-1<x<1).
  - **8 binary real recipes:** `add`, `sub`, `mul`, `div` (y≠0), `avg`, `logx` (x>0, y>0, x≠1), `pow` (x>0 principal chart), `hypot`.
  - **6 constants + 2 ports (`x`, `y`):** real constants `1`, `-1`, `2`, `e = exp(1)`, `pi = 4·(arctan(1/2) + arctan(1/3))`. Complex-only constant `i` (`RDDDTD`) is excluded from the real-valued main grid and tracked explicitly in metadata as the complex-chart generator for the catalog's complex trig/inverse-trig lowerings.
- **Size bound:** Exhaustive enumeration of all **43 size-≤-2 templates** across all 28 operators (**2,912 concrete fillings**), combined with all **19 catalog-defined multi-step lowerings** (size > 2) from `shadow.txt` pp. 20–22.
- **Strict evidence labeling (numerical agreement is NEVER claimed as proof):**
  1. `proved_lean` (**49 edges**): Universally proved in Lean 4 (`OperatorMap.lean` or `OperatorMapStage2.lean`) over the stated exact domain.
  2. `exact_symbolic_stage1` (**56 edges**): Exact symbolic rational identity in ℚ[x, y] from Stage 1 (not individually duplicated as a Lean lemma).
  3. `catalog_recipe` (**5 edges**): Complex-chart lowering taken directly from `shadow.txt` C.2 (`sin`, `cos`, `arcsin`, `arccos`, `arctan` via complex `exp`/`ln`/`i`/`IM`), not proved over ℝ.
  4. `numerical_grid` (**36 edges**): Consistent within relative tolerance 10⁻¹⁰ on deterministic real grids G₁_R (14 points) and G₂_R (64 pairs), with matching grid refusal pattern; **not proved**.

### 2.2 Stage-2 Main Structural Findings
- **`exp` and `ln` bridge Stage 1's two groups:**
  - `ln(exp(x) · exp(y)) = x + y` (globally on ℝ², proved in Lean: `exp_ln_bridge_add`).
  - `exp(ln(x) + ln(y)) = x · y` (on x > 0, y > 0, proved in Lean: `exp_ln_bridge_mul`).
- **Closure structure of the 28 unary+binary operators:**
  - **Real proved closure from `{avg, div, mul, sub, exp, ln}` (+ const `1`):** reaches **22 / 28 operators** (all 9 rational + `exp`, `ln`, `sqrt`, `sigma`, `sinh`, `cosh`, `tanh`, `arsinh`, `arcosh`, `artanh`, `logx`, `pow`, `hypot`).
  - **Missing on the real line (6 operators):** `{sin, cos, tan, arcsin, arccos, arctan}`.
  - **Adding `{sin, cos}`:** reaches **25 / 28** (`tan = sin / cos`), leaving the 3 real inverse trig charts `{arcsin, arccos, arctan}`.
  - **Complex catalog closure (+ `i`, `IM`):** reaches **28 / 28** via the catalog's own C.2 lowerings (`catalog_recipe`).
- **Mechanically discovered size-≤-2 non-rational identities (19 genuine hits):**
  - All 11 real inverse pairs (`exp`/`ln`, `sqr`/`sqrt` on x≥0, `sin`/`arcsin`, `cos`/`arccos`, `tan`/`arctan`, `sinh`/`arsinh`, `cosh`/`arcosh`, `tanh`/`artanh`) — proved in Lean with exact domain guards and branch-cut separation (`sqrt((-1)²) ≠ -1`).
  - Unexpected `logx`/`pow`/`div` identities found by the size-≤-2 search and **proved in Lean**:
    - `logx(pow(x, x), x) = 1/x` (`inv`, for x > 0, x ≠ 1) — `logx_pow_self_eq_inv`
    - `logx(x, pow(x, x)) = x` (`id`, for x > 0, x ≠ 1) — `logx_self_pow_eq_id`
    - `pow(x, div(x, x)) = x` (`id`, for x > 0) — `pow_div_self_eq_id`
    - `Swap(logx) = inv ∘ logx` — `logx_swap_eq_inv`

---

## 3. Lean 4 Coverage vs. Computed Results

| Lean file | Theorems | Sorry | Axioms | What is proved |
|---|---:|---:|---|---|
| `OperatorMap.lean` | 21 | 0 | `propext, Classical.choice, Quot.sound` | Guard-line separation (`refusalLocus_eq_iff`), cross-mul soundness, size-≤-2 template completeness (11 unary, 32 binary, 43 total), strict 4-op basis, value-only 3-op basis, refusal-split witnesses |
| `OperatorMapStage2.lean` | 35 | 0 | `propext, Classical.choice, Quot.sound` | All real inverse pairs & branch-cut witness, all 12 real non-rational catalog lowerings, `exp`/`ln` cross-group bridge, `logx`/`pow` size-≤-2 identities, even symmetries |
| **Total (Operator Map)** | **56** | **0** | Standard only | — |

Computed by Python scripts (not re-proved inside Lean): full 194-behavior / 179-value-class tables, all 512-subset reachability scans in Stage 1, and the 2,912-filling real numerical grid scan in Stage 2 (where every non-Lean hit is explicitly labeled `exact_symbolic_stage1`, `catalog_recipe`, or `numerical_grid`).

---

## 4. Figures & Data Files
- `operator_rebuilds.png` — Stage-1 rational rebuild graph (plain labels).
- `full_catalog_map.png` — Stage-2 full 36-tag catalog map (real proved closure + complex chart).
- `operator_map.json` — extensible master JSON (schema v2.0, Stages 1 and 2).
- `behaviors.csv`, `templates.csv`, `rebuild_edges.csv`, `specializations.csv`, `reachability_summary.json` — Stage-1 exact tables.
- `stage2_catalog_ops.csv`, `stage2_rebuild_edges.csv`, `stage2_summary.json` — Stage-2 extended tables with evidence levels.
