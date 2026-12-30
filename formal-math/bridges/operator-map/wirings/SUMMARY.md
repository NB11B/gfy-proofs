# Mechanical Discovery of Higher-Level Operator Wirings

**Date:** 2026-12-30  
**Workspace:** `/workspace/research/higher-operators/wirings/`  
**Status:** Exhaustive enumeration complete (4,844 raw wirings → 4,335 unique non-trivial wirings); Level-3 equality search complete (441 pairs); 30 theorems proved in Lean 4 with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Pre-Declared Grammar, Bounds, and Scoring Rule (Grok Bot's Choices)

All choices below were fixed before running the search:

- **Filler pool (the 9 purely rational catalog operators):**
  - Unary pool U = { `inv`, `half`, `minus`, `sqr` } (4 operators).
  - Binary pool B = { `add`, `sub`, `mul`, `div`, `avg` } (5 operators).
  - No constant holes were included; every hole is an operator hole.
- **Grammar of wirings:** Finite expression trees with input leaves (`x` for unary output; both `x` and `y` required syntactically for binary output) and typed operator holes `u1, u2, ...` (filled from U) and `b1, b2, ...` (filled from B), numbered in left-to-right preorder of first appearance. Reusing a hole name (e.g., `u1(u1(x))` or `b1(b1(x, x), x)`) is allowed.
- **Size bounds:** Size = number of operator-application nodes.
  - **Bound A:** ALL wirings of size 1, 2, and 3 (no hole-count cap).
  - **Bound B:** ALL wirings of size 4 with at most 2 distinct operator holes.
- **Exact rational evaluation & refusal tracking (sampled grid for deduplication):**
  - Unary output grid G₁ = (-3, -2, -1, -1/2, 0, 1/2, 1, 2, 3) (9 exact rationals).
  - Binary output grid G₂ = (-2, -1, 0, 1/2, 2)² (25 exact rational pairs).
  - Division by 0 returns an explicit refusal token (`None`), distinct from any rational value.
  - *Honesty note:* Behavioral deduplication and scoring across the 4,844 raw wirings use exact rational arithmetic on these finite grids (G₁, G₂). All main discoveries were subsequently proved universally over all of ℚ (and `Option ℚ`) in Lean 4.
- **Deduplication & triviality filter:** Drop single-hole identity wirings (`u1(x)`, `b1(x, y)`) and any wiring whose output table ignores a declared hole. Group wirings with identical exact result tables across all fillings (up to permutation of same-kind holes) and keep the smallest representative.
- **Pre-declared mechanical scoring rule:**
  - `distinct_catalog_targets`: how many distinct Level-1 catalog operators (+ `id` for unary) are reproduced identically on the grid (including exact refusal positions) by at least one filling.
  - `catalog_hits`: total number of fillings reproducing a catalog operator (+ `id` for unary).
  - `recurrence_score = 10 × distinct_catalog_targets + catalog_hits`.
  - `distinct_new_behaviors`: distinct non-refused, non-constant, non-catalog behaviors produced.
- **Follow-up diagnostic score (added after observing degeneracy in the raw ranking):**
  - `genuine_synthesis_score`: same formula, but counts only fillings where the reproduced catalog target does **not** already appear among the plugged-in operator holes. This removes trivial padding via `avg(y, y) = y` or `sub(y, y) = 0`.

---

## 2. Enumeration Counts

| Output arity | Size 1 | Size 2 | Size 3 | Size 4 (≤2 holes) | Raw total | Dropped (single-hole) | Dropped (ignores hole) | Dropped (behaviorally dup) | Unique non-trivial |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Unary (`x`) | 2 | 9 | 62 | 195 | **268** | 1 | 0 | 29 | **238** |
| Binary (`x, y`) | 2 | 30 | 494 | 4,050 | **4,576** | 1 | 0 | 478 | **4,097** |

---

## 3. What Came Out: Raw Ranking vs. Genuine Synthesis

### 3.1 Why the Raw Score Was Dominated by Padding (Important Diagnostic)
Under the pre-declared raw score, the top-ranked binary-output wirings were 3-hole size-3 templates such as `b1(b2(b3(x, y), y), y)` (score 71, 21 hits) and `b1(x, b2(b3(y, y), y))` (score 70, 20 hits). Inspecting their fillings showed why: because `avg` is idempotent (`avg(y, y) = y`) and `sub(y, y) = 0`, a 3-hole binary template can waste two holes on `avg` or `sub` and collapse to `b1(x, y)`, trivially hitting all 5 binary catalog operators.

Filtering to **genuine synthesis** (the target operator is not one of the plugged-in holes) removes this padding cleanly and reveals the real structure.

### 3.2 Genuinely New Recurring Wirings That Emerged From the Search
Two closely related unary-output wirings — **not** among our previously hand-picked forms — surfaced at the top of the size-2 unary rankings:

1. **`LeftSelfDiag(B)(x) = B(B(x, x), x)`** (size 2, **1 hole**):
   - From a single binary operator alone, it synthesizes **3** unary catalog targets with exact refusal agreement:
     - `sub` → `(x - x) - x = -x` (`minus`)
     - `div` → `(x / x) / x = 1/x` (`inv`, including refusal at `x = 0`)
     - `avg` → `avg(avg(x, x), x) = x` (`id`)
   - (And `add` → `3x`, `mul` → `x³`.)
   - **Why it works (proved in Lean for any group G):** For the division operation `B(a, b) = a · b⁻¹` of *any* group, `B(x, x)` manufactures the identity element `e` from `x` itself, and feeding it into the left slot yields `e · x⁻¹ = x⁻¹` without ever needing a constant for the identity.

2. **`DiagFeed(B1, B2)(x) = B1(B2(x, x), x)`** (size 2, **2 holes**):
   - Ranked **#1** among all size-2 unary wirings (both raw score 57 and genuine-synthesis score 57).
   - Synthesizes **all 5** unary targets (`id`, `minus`, `inv`, `half`, `sqr`) purely from binary catalog operators, without using any unary operator:
     - `(add, sub)` → `id`, `(sub, sub)` → `minus`, `(div, div)` → `inv`, `(avg, sub)` → `half`, `(mul, avg)` → `sqr`.

3. **Size-4 binary genuine-synthesis leader:** `b1(x, b1(u1(b1(y, y)), y))` (size 4, 2 holes) ranked #1 by binary genuine synthesis (score 35, 5 hits across `add`, `div`, `sub`), via identities such as `sub(x, sub(half(sub(y, y)), y)) = x + y` and `mul(x, mul(inv(mul(y, y)), y)) = x / y`. Unlike `LeftSelfDiag`, this is a longer algebraic trick rather than a minimal primitive, but we report it transparently as the mechanical #1 at size 4.

### 3.3 Recovery of Previously Known Forms (and Their Exact Ranks)

| Known form | Wiring | Arity | Size | Raw rank | Genuine-synthesis rank (within size ≤ 2 / overall) | Hits (targets) |
|---|---|---:|---:|---:|---:|---|
| `Diag` | `b1(x, x)` | 1 | 1 | #179 / 238 | #4 of 9 (size ≤ 2) | 2 (`id`, `sqr`) |
| `Comp` | `u1(u2(x))` | 1 | 2 | #175 / 238 | #7 of 9 (size ≤ 2) | 2 (`id`, `sqr`) |
| `Iter2` | `u1(u1(x))` | 1 | 2 | #217 / 238 | #9 of 9 (size ≤ 2) | 1 (`id` via `minus`) |
| `Iter3` | `u1(u1(u1(x)))` | 1 | 3 | #178 / 238 | — | 2 (`inv`, `minus`) |
| `Conj` (involution) | `u1(u2(u1(x)))` | 1 | 3 | #102 / 238 | — | 5 (`half`, `inv`, `minus`) |
| `Swap` | `b1(y, x)` | 2 | 1 | #177 / 4,097 | — (0 non-self hits; fixes `add`, `avg`, `mul`) | 3 (`add`, `avg`, `mul`) |
| `RightTwist` | `b1(x, u1(y))` | 2 | 2 | #163 / 4,097 | **#1 of 30 (size ≤ 2)**, **#3 / 4,097 overall** | 3 (`add`, `div`, `sub`) |
| `PostComp` | `u1(b1(x, y))` | 2 | 2 | #944 / 4,097 | #4 of 30 (size ≤ 2) | 1 (`avg` via `half(add)`) |
| `LeftTwist` | `b1(u1(x), y)` | 2 | 2 | #3,305 / 4,097 | 0 hits (20 new behaviors) | 0 |
| `BothTwist` | `b1(u1(x), u1(y))` | 2 | 3 | #112 / 4,097 | — | 4 (`avg`, `div`, `mul`) |
| `BinTransport` (invol.) | `u1(b1(u1(x), u1(y)))` | 2 | 4 | #174 / 4,097 | — | 3 (`add`, `avg`, `sub` via `minus`) |

*Refusal subtlety caught mechanically:* `RightTwist(inv, div)` did **not** match `mul` on G₂ because `div(x, inv(0))` is refused at `y = 0` whereas `mul(x, 0) = 0` is not. Similarly, `BinTransport(inv, mul)` did not match total `mul` because it refuses `x = 0` or `y = 0`.

### 3.4 Known Forms That Cannot Arise in This Grammar (and Why)
- **Unbounded iteration `Iter(f, n)`** (for arbitrary `n ∈ ℕ`): any wiring in this grammar is a fixed finite tree of size ≤ 4; only fixed-depth slices (`Iter2`, `Iter3`) appear.
- **`Map` and `Fold`:** they act on variable-length collections (`List ℚ`), whereas every tree of size `n` in this grammar has at most `n + 1` leaves (proved in Lean: `wiringTree_leaves_le_size_add_one`) and fixed input arity 1 or 2.
- **Formal differentiation `Diff`:** requires inspecting the symbolic structure of a rational recipe (product/quotient/chain rules), not merely calling an operator hole as a black box.
- **`CommResidual` (`b1(u1(u2(x)), u2(u1(x)))`):** requires 5 operator nodes, one above our size-4 bound.

---

## 4. One Level Up (Level 3): Mechanical Equality Search

We took the 22 `Bin → Bin` Level-2 operators formed from `IdB`, `Swap`, and the four unary catalog operators applied via `RightTwist`, `LeftTwist`, `PostComp`, `BothTwist`, and `BinTrans`, and mechanically tested all 441 ordered pairwise compositions `L1 ∘ L2` across all 5 binary catalog operators on G₂:

- **45 exact composition collapses** (`L1 ∘ L2 = L3` in the pool) and **152 commuting pairs** (`L1 ∘ L2 = L2 ∘ L1`) were found mechanically.
- **Key structural laws discovered:**
  1. `RightTwist(u) ∘ LeftTwist(u) = LeftTwist(u) ∘ RightTwist(u) = BothTwist(u)` for all `u`.
  2. `PostComp(u) ∘ BothTwist(u) = BothTwist(u) ∘ PostComp(u) = BinTrans(u)` — **mechanically decomposing `BinTransport` as the commuting product `PostComp ∘ RightTwist ∘ LeftTwist`**.
  3. `Swap` commutes with `PostComp(u)`, `BothTwist(u)`, and `BinTrans(u)` for all `u`, and is the **only** non-identity operator in the pool absorbed by `Diag` (`Diag ∘ Swap = Diag`).
  4. **Even-function absorption:** `RightTwist(minus) ∘ RightTwist(sqr) = RightTwist(sqr)` (and likewise for `LeftTwist`, `BothTwist`, `BinTrans`), because `(-y)² = y²`.
  5. **Refusal separation at Level 3:** `RightTwist(minus)² = IdB` holds identically, whereas `RightTwist(inv)² ≠ IdB` because `inv(inv(0))` refuses `y = 0`.

---

## 5. Lean 4 Verification vs. Script-Only Results

- **Proved universally in Lean 4 (`WiringDiscoveries.lean`, 30 theorems):**
  - Zero errors, zero warnings, zero `sorry`, zero `native_decide`.
  - Audited via `AuditAxioms.lean`: standard axioms only (`propext`, `Classical.choice`, `Quot.sound`; 9 theorems axiom-free).
  - Covers: `leftSelfDiag_group_inv` (for any group G), all 3 catalog syntheses of `LeftSelfDiag` (including guarded `Option ℚ` equality `LeftSelfDiagOpt opDivOpt = opInvOpt`), all 5 syntheses of `DiagFeed`, `RightTwist` syntheses and refusal separation (`rightTwist_divOpt_invOpt_ne_mulOpt`), `PostComp`, size-4 `Size4Twist` syntheses, 13 polymorphic Level-3 laws (decomposition of `BothTwist` and `BinTrans`, `Swap` commutations, even-function absorption, refusal witness `l3_rightTwist_invOpt_sq_ne_id`), and the exact syntactic leaf bound `wiringTree_leaves_le_size_add_one`.
- **Script-only (sampled on exact rational grids G₁, G₂):**
  - Exhaustive deduplication and ranking of all 4,844 raw wirings (`wirings_ranked.csv`, `synthesis_arity1.csv`, `synthesis_arity2.csv`) and the 441-pair Level-3 table (`l3_discoveries.json`).

---

## 6. Files Produced
- `/workspace/research/higher-operators/wirings/SUMMARY.md` — this report (clean plain-text/Unicode Markdown).
- `/workspace/research/higher-operators/wirings/enumerate_wirings.py` — exhaustive wiring generator, deduplicator, and scorer.
- `/workspace/research/higher-operators/wirings/analyze_wirings_and_l3.py` — per-size breakdown, genuine-synthesis filter, and Level-3 composition search.
- `/workspace/research/higher-operators/wirings/wirings_ranked.csv` — full 4,335-row ranked table of all unique non-trivial wirings.
- `/workspace/research/higher-operators/wirings/synthesis_arity1.csv` & `synthesis_arity2.csv` — genuine-synthesis rankings for unary and binary outputs.
- `/workspace/research/higher-operators/wirings/l3_discoveries.json` — all 45 Level-3 collapses and 152 commuting pairs.
- `/workspace/research/higher-operators/wirings/WiringDiscoveries.lean` — 30-theorem Lean 4 proof file.
- `/workspace/research/higher-operators/wirings/AuditAxioms.lean` & `compile.sh` — axiom verification harness and standalone build script.
