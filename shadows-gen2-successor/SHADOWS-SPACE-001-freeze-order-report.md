# SHADOWS-SPACE-001 — Work Package 6.2: Lean Freeze Order (`dyadicCentroid` vs. `ternaryOwner`)

> **Lean file:** `Work/formal-math/ShadowsSpace001FreezeOrder.lean`
> **Lean SHA-256:** `18a7abfdd967e11833308557eaf753522ba053909c5d036f8b41af67ec354913`
> **Toolchain:** Lean 4.37.1 (`lean` exit code `0`, zero `sorry`, zero custom axioms, zero Mathlib dependency)
> **Companion checker:** `Work/shadows-gen2-successor/ext_freeze_order_check.py` (SHA-256: `f0ca8f044d9e6f80519b4205363804351a40a9a3204e4e79b98488db51dcd7f7`, exit code `0`)
> **Reference (read-only):** `~/Documents/kanat-alexander-shadows-review.md` and `Work/SHADOWS/proofs/ShadowGrammar/ShadowGrammar/InverseBarycentric.lean`

## 1. Acceptance Checks

| Check | Result |
| --- | --- |
| **Lean compilation** | `lean Work/formal-math/ShadowsSpace001FreezeOrder.lean` exited `0`; zero `sorry`, zero custom axioms, no floats |
| **Shared construction + 2 projections** | `Construction` carries both `dyadicCentroid` (`2^n` denominator) and `ternaryOwner` (`T` ownership) plus `OpCounts` |
| **Distinction / freeze-order theorem** | Both non-factorization directions proved (`same_ternary_and_counts_diff_centroid`, `no_centroid_from_ternary`, `same_ratio_diff_ternary`, `no_ternary_from_ratio`, `projections_distinct`) |
| **Immutability check** | Pre == Post SHA-256 across all **22/22** prior locked files (19 in `Work/shadows-gen2-successor/` + 3 from Work Package 6.1) |

## 2. Proved Theorems & `#print axioms`

- `left_nest_conserved`, `right_nest_conserved`, `unfinished_d1_conserved`, `exact_ternary_conserved`
- `same_ternary_and_counts_diff_centroid` — `[propext]`
  - `B(B(a, b), c)` (`(1, 1, 2)/4`) and `B(a, B(b, c))` (`(2, 1, 1)/4`) share `ternaryOwner = none` and `OpCounts = ⟨2, 0, 0, 0⟩` yet produce distinct `dyadicCentroid` readouts.
- `no_centroid_from_ternary` — `[propext, Classical.choice, Quot.sound]`
  - No positive-denominator function of `ternaryOwner` alone recovers `dyadicCentroid` (freeze order).
- `same_ratio_diff_ternary` — `[propext]`
  - Depth-1 unfinished binary `(2, 1, 1)/4` (`t=0`) and exact ternary `T` split `(2, 1, 0)/3` (`t=1`) share the `2:1` ownership-ratio frame yet differ on `ternaryOwner` and unfinished mass (`1/4 ≠ 0/3`).
- `no_ternary_from_ratio` — `[propext]`
  - No boolean resolver seeing only `ratioTwoToOne` separates unfinished `D`-nesting from exact ternary `T`.
- `projections_distinct` — `[propext]`

## 3. Next Steps

The entire `SHADOWS-SPACE-001` Lean thread (WP 6.1 unfinished-binary thirds + WP 6.2 freeze order) and Phase 5 extension suite (Option B, Option A, WP 5.2, WP 5.3, `C′` parity, WP 5.4, WP 5.5) are verified and hash-locked:

1. **Next Falsification Check (Depth):** Couple `ShadowsSpace001FreezeOrder.lean` directly to `InverseBarycentric.lean`'s ordered trajectory decoder (`forwardTrajectory` / inverse recovery) inside the `ShadowGrammar` lake project to prove ordered wire history strictly refines both projections simultaneously.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Roll the complete locked hash ledger (`index.md`, Phases 1–4, all 7 Phase 5 deliverables, WP 6.1, and WP 6.2) into the **Revision 03 whitepaper addendum**.
