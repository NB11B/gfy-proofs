# SHADOWS-SPACE-001 — Work Package 6.1: Lean Unfinished-Binary Thirds

> **Lean file:** `Work/formal-math/ShadowsSpace001Thirds.lean`
> **Lean SHA-256:** `cd273f883f58b7700fa4a0f0ae4151d50140e9591b1db09c42ddd7ad01b5d547`
> **Toolchain:** Lean 4.37.1 (`lean` exit code `0`, zero `sorry`, zero custom axioms, zero Mathlib dependency)
> **Axioms verified (`#print axioms`):** `[propext, Classical.choice, Quot.sound]` only
> **Companion checker:** `Work/shadows-gen2-successor/ext_thirds_check.py` (SHA-256: `59e78ba76bbe4f0e72d1b73d711612e3d1997026dd186340e05db970d83048eb`, exit code `0`)
> **Resolution:** **Outcome B — Formal Fiber Counterexample (No-Go Theorem for Finite `D`-only Return)**

Reference: `~/Documents/kanat-alexander-shadows-review.md` (unfinished-binary recurrence `x = B(a, B(x, b)) = (1/2)a + (1/4)x + (1/4)b`).

## 1. Acceptance Checks

| Check | Result |
| --- | --- |
| **Lean compilation** | `lean Work/formal-math/ShadowsSpace001Thirds.lean` exited `0`; zero `sorry`, zero custom axioms, no floats |
| **Exact `2/3 : 1/3` proof** | Kernel-checked `a_eq_two_b`, `conservation`, `three_b_plus_one`, `three_a_plus_two`, `normalized_ratio_two_thirds`, `normalized_ratio_one_third`, `truncation_gap_a`, `truncation_gap_b`, `lt_denom`, `exists_depth_exceeding`, and `table_depth_0`–`table_depth_4` |
| **`DTBR` Return question** | **Outcome B (No-Go + Fiber Counterexample):** `three_not_dvd_pow2`, `no_exact_thirds_power_of_two`, `fiber_counterexample_unfinished_thirds`, `no_frame_resolver` |
| **Exact-rational companion check** | `ext_thirds_check.py` exited `0` (depths `0..16`, exact table `0..4`, `3 ∤ 2^d` for `d = 0..64`, fiber `H1` vs `H2`) |
| **Immutability check** | Pre == Post SHA-256 across all **19/19** prior locked files in `Work/shadows-gen2-successor/` (`SHADOWS-SPACE-001-index.md`, Phases 1–4, and all 14 Phase 5 files) |

## 2. Proved Theorems (`ShadowsSpace001Thirds`)

- `unfinished_eq_one (n)` — `(state n).u = 1` (unfinished mass `1 / 4^n`)
- `unfinished_pos (n)` — `0 < (state n).u` at every finite depth
- `a_eq_two_b (n)` — `(state n).a = 2 * (state n).b`
- `b_pos_of_pos (n) (hn : 1 ≤ n)` — `0 < (state n).b`
- `three_b_plus_one (n)` — `3 * (state n).b + 1 = 4^n`
- `three_a_plus_two (n)` — `3 * (state n).a + 2 = 2 * 4^n`
- `conservation (n)` — `(state n).a + (state n).b + (state n).u = 4^n`
- `normalized_ratio_two_thirds (n)` — `3 * (state n).a = 2 * ((state n).a + (state n).b)`
- `normalized_ratio_one_third (n)` — `3 * (state n).b = (state n).a + (state n).b`
- `truncation_gap_a (n)` — `2 * 4^n - 3 * (state n).a = 2` (gap `2 / (3 * 4^n)`)
- `truncation_gap_b (n)` — `4^n - 3 * (state n).b = 1` (gap `1 / (3 * 4^n)`)
- `lt_denom (n)` / `exists_depth_exceeding (M)` — `n < 4^n`, so `1 / 4^n → 0`
- `table_depth_0` .. `table_depth_4` — exact `(0/1, 0/1, 1/1)`, `(2/4, 1/4, 1/4)`, `(10/16, 5/16, 1/16)`, `(42/64, 21/64, 1/64)`, `(170/256, 85/256, 1/256)`
- `three_not_dvd_pow2 (d)` — `¬ (3 ∣ 2^d)`
- `no_exact_thirds_power_of_two (k d)` — `3 * k ≠ 2^d` (no finite `D`-only dyadic denominator realizes exact `1/3` or `2/3` with zero unfinished mass)
- `fiber_counterexample_unfinished_thirds` — `H_1` (depth 1: `(2, 1, 1) / 4`) and `H_2` (depth 2: `(10, 5, 1) / 16`) satisfy the exact same `ratioFrame` (`b > 0 ∧ a = 2 * b`) yet disagree on unfinished mass (`1/4 ≠ 1/16`) and realized `a`-mass (`2/4 ≠ 10/16`)
- `no_frame_resolver (f : Prop → Bool)` — `f (ratioFrame (state 1)) = f (ratioFrame (state 2))`

## 3. Interpretation

While the normalized realized ownership ratio is identically `2/3 : 1/3` at every depth `n ≥ 1` and converges to `(2/3, 1/3, 0)` as `n → ∞`, **no finite `D`-only binary word can Return exact `2/3 : 1/3` with zero unfinished mass** (`3 ∤ 2^d` and `u_n = 1 > 0`). Thus, in the frozen `D/T/B/R` generator set, **`T` (Triple) remains an irreducible primitive for finite exact thirds**, while the midpoint recurrence is a geometric/limiting observation of `D`-nesting.

## 4. Next Steps

1. **Next Falsification Check (Depth):** Formalize the `DTBR` `R`-receipt rule over `InverseBarycentric.lean` to separate the dyadic centroid readout (`2^n`) from ternary `T` ownership as two distinct projections of one construction (Step 3 of `SHADOWS-SPACE-001 — freeze order` in `kanat-alexander-shadows-review.md`).
2. **Next Coverage Expansion Tier (Breadth & Scale):** Roll the complete locked hash ledger (`SHADOWS-SPACE-001-index.md`, Phases 1–4, all 7 Phase 5 deliverables, and WP 6.1 Lean proof) into the **Revision 03 whitepaper addendum**.
