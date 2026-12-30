# Coupling semantics for centroid and ternary owner

**Date:** 2026-12-29  
**Lean module:** `DetMapCoupling.lean`  
**Companion:** `DetMapGeneral.lean` (paper semantics, where `B` is a bond), `DeterminationMap.lean` (original lookup-table version).

## 1. Coupling semantics (choices marked * are Grok Bot's)

`DetMapGeneral` proved an obstruction (`DetMapGeneral.obstruction`): no semantics in which only `D` and `T` split can match gfy-proofs' `ShadowsSpace001Coupling` table on `[D, B]` and `[B, D]`. Here we formalize and certify the alternative **Coupling semantics**, where `B` is a halving/midpoint step matching gfy's `B(x, y)` notation:

* *Live stack (`chainOfC`):* `D`, `B`, and `T` each push a live fan onto the stack. Because `B` halves rather than bonds, no fan is held.
* *Return (`R`):* pops the innermost live fan (whether `D`, `B`, or `T`); on an empty stack `R` is refused and changes nothing.
* `D` (right/open halving): halves the unfinished mass `wc`, alternating parked halves `a, b, a, b, ...` (unrolling gfy's `Thirds` recurrence and right-nesting `B(a, B(b, c))`).
* *`B` (left/midpoint halving):*
  - When mass is already parked in `a` (`wa > 0`), `B` halves `wa` into `a` and `b` (`leaf .a ↦ mid (leaf .a) (leaf .b)`), leaving `wc` unchanged (left-nesting `B(B(a, b), c)`).
  - When `wa = 0` (e.g. at the root), `B` halves the open mass `wc` into `a` and `c` (matching `D` at parity `false`, flipping parity to `true`).
* `T` (ternary split): gives `2/3` of the open mass `wc` to `a` and `1/3` to `b`, closing it (`wc = 0`). *As in `DetMapGeneral`, once `wc = 0`, later live splits do not change the total weights or ternary owner.
* *Readouts:* `centroidC` is reduced to lowest terms; `ownerC` is `.exactThirds 2 1 0` iff `.T ∈ chainOfC w`, else `.none`.

### Are `D` and `B` interchangeable?

**No.** Even though both halve, `D` and `B` are not redundant or interchangeable:
* `D_B_not_interchangeable`: `centroidC [D, B] = (1, 1, 2)/4 ≠ (2, 1, 1)/4 = centroidC [B, D] = centroidC [D, D]`.
* `no_interchangeable_matches_coupling`: **no** semantics in which `D` and `B` are interchangeable (i.e. rewriting `B ↦ D` preserves the centroid) can match gfy's Coupling table on both `[D, B]` and `[B, D]`.

### Examples

| Word | `chainC` | `centroidC` | `ownerC` | `ratioC` | `centroidG` (paper) |
|---|---|---|---|---|---|
| `[]` | `[]` | `(0, 0, 1)/1` | `none` | `false` | `(0, 0, 1)/1` |
| `[D]` | `[D]` | `(1, 0, 1)/2` | `none` | `false` | `(1, 0, 1)/2` |
| `[B]` | `[B]` | `(1, 0, 1)/2` | `none` | `false` | `(0, 0, 1)/1` |
| `[D, D]` | `[D, D]` | `(2, 1, 1)/4` | `none` | `true` | `(2, 1, 1)/4` |
| `[D, B]` | `[D, B]` | `(1, 1, 2)/4` | `none` | `false` | `(1, 0, 1)/2` |
| `[B, D]` | `[B, D]` | `(2, 1, 1)/4` | `none` | `true` | `(1, 0, 1)/2` |
| `[T]` | `[T]` | `(2, 1, 0)/3` | `exactThirds 2 1 0` | `true` | `(2, 1, 0)/3` |
| `[D, B, T]` | `[D, B, T]` | `(7, 5, 0)/12` | `exactThirds 2 1 0` | `false` | `(5, 1, 0)/6` |
| `[T, B, R, R]` | `[]` | `(0, 0, 1)/1` | `none` | `false` | `(2, 1, 0)/3` (held) |

## 2. Agreement with gfy

* `agree_coupling_all` (`agree_DB`, `agree_BD`, `agree_T`, `agree_nil`): `centroidC` and `ownerC` match gfy's `ShadowsSpace001Coupling` table on **all three** witness entries `[D, B]`, `[B, D]`, `[T]`, and on `[]`.
* `left_nest_reached`: `centroidC [D, B] = (1, 1, 2)/4` reaches `FreezeOrder.cLeftNest` (which `DetMapGeneral.left_nest_outside_recipe` proved unreachable under the paper semantics).
* `freeze_agree_C`: `conOfC [D, D]` matches `cRightNest` and `cUnfinishedD1`, and `conOfC [T]` matches `cExactTernary`, on all four fields.
* `thirds_agree_C`: for every `n`, `wireOfDepth n = D^(2n)` gives gfy's `Thirds.state n` and `ownerC = none`.

## 3. Relating theorems (Coupling vs. paper semantics)

* `agree_noB`: on every `B`-free word (`{D, T, R}`), `centroidC w = centroidG w` and `ownerC w = ownerG w` identically (proven via the unreduced identity `rawOfC_map_eq_rawOf`).
* `agree_leading_B_splits`: on every word `.B :: w` with `w` over `{D, T}`, rewriting the leading `B ↦ D` gives `centroidC (.B :: w) = centroidG (.D :: w)` and `ownerC (.B :: w) = ownerG (.D :: w)`.
* `semantics_disagree`: the two semantics disagree on `centroid` at `[D, B]` and `[B, D]`, and on `owner` and `legal` at `[T, B, R, R]`.
* `WireC.centroidC_not_det_centroidG` and `WireC.centroidG_not_det_centroidC`: on the full Wire domain, neither centroid determines the other.

## 4. Matrix totals and cell-by-cell comparison

| Domain | Nodes | Arrows | Non-arrows | Open | Diff vs. `DetMapGeneral` | Diff vs. Table (`DeterminationMap.Wire`) |
|---|---:|---:|---:|---:|---|---|
| `WireC` (all `{D,T,B,R}`) | 19 | 80 | 262 | 0 | **0 / 342** (`changed_vs_general`) | **2 / 306**: `(endpoint, owner)`, `(counts, owner)` (`changed_vs_table`) |
| `LegalC` (no refused `R`) | 10 | 21 | 69 | 0 | **0 / 90** (`changed_legal`) | n/a |
| `SplitC` (`{D, T}` only) | 10 | 35 | 55 | 0 | **0 / 90** (`changed_split`) | n/a |
| `NoRC` (`{D, T, B}`, no `R`) | 10 | 30 | 60 | 0 | **5 / 90** vs. paper on `{D, T, B}` | n/a |

**Total in `DetMapCoupling.lean`:** 4 domains, 49 nodes, 166 arrows, 446 non-arrows, 0 open (612 off-diagonal cells, all certified by `matrix_sound`).

### Where the two semantics structurally diverge

Although the full 19×19 Wire matrix, the 10×10 Legal matrix, and the 10×10 `{D, T}` matrix are **cell-for-cell identical** between paper semantics (`WireG`) and Coupling semantics (`WireC`), the two semantics diverge cleanly in two places:

1. **On gfy's 3 Coupling witnesses `{[D, B], [B, D], [T]}`:**
   - Paper (`WireG.centroid_not_det_history_on_witnesses`): `centroidG` does **not** determine `history` (`[D, B]` and `[B, D]` collide at `(1, 0, 1)/2`).
   - Coupling (`WireC.centroid_det_history_on_witnesses`): `centroidC` **does** determine `history` (3 distinct values).
2. **On Return-free words `{D, T, B}` (`NoRC` vs. paper `NoRG`):**
   - Under paper semantics, `B` moves no mass, so `splits` determines `chainG`, `centroidG`, and `ratioG`, while `chainG` does not determine `history` or `counts`.
   - Under Coupling semantics (`NoRC`), `B` is a live halving step, so `chainC` is equivalent to `history` (gaining `chainC → history` and `chainC → counts`), while `splits` (which drops `B`) loses its arrows to `chainC`, `centroidC`, and `ratioC` (5 changed cells out of 90). `splits → ownerC` still holds because without `R`, a `T` is live iff `T ∈ splits`.

## 5. Equivalence classes and Hasse diagrams

Both `WireG` (paper semantics) and `WireC` (Coupling semantics) have the **exact same 16 equivalence classes** on the 19-node Wire domain:
* `{history, trajectory, bits}` (top)
* `{endpoint, counts}`
* 14 singletons: `tail`, `len`, `chain`/`chainC`, `centroidG`/`centroidC`, `ownerG`/`ownerC`, `ratioG`/`ratioC`, `head`, `startsD`, `numD`, `numT`, `hasD`, `splits`, `splitGain`, `viewsG`/`viewsC`.

### Hasse diagram — Paper semantics (`WireG`)

```mermaid
graph TD
  history["history = trajectory = bits"]
  endpoint["endpoint = counts"]
  history --> tail
  history --> endpoint
  history --> chain
  history --> head
  history --> splits
  history --> viewsG
  endpoint --> len
  endpoint --> numD
  endpoint --> numT
  endpoint --> splitGain
  chain --> centroidG
  centroidG --> ownerG
  centroidG --> ratioG
  head --> startsD
  numD --> hasD
  splits --> numD
  splits --> numT
  splits --> splitGain
  viewsG --> ownerG
  viewsG --> ratioG
  viewsG --> hasD
```

### Hasse diagram — Coupling semantics (`WireC`)

```mermaid
graph TD
  history["history = trajectory = bits"]
  endpoint["endpoint = counts"]
  history --> tail
  history --> endpoint
  history --> chainC
  history --> head
  history --> splits
  history --> viewsC
  endpoint --> len
  endpoint --> numD
  endpoint --> numT
  endpoint --> splitGain
  chainC --> centroidC
  centroidC --> ownerC
  centroidC --> ratioC
  head --> startsD
  numD --> hasD
  splits --> numD
  splits --> numT
  splits --> splitGain
  viewsC --> ownerC
  viewsC --> ratioC
  viewsC --> hasD
```

## 6. Key questions compared across all three versions

| Question | Table (`DeterminationMap.Wire`) | Paper (`DetMapGeneral`) | Coupling (`DetMapCoupling`) |
|---|---|---|---|
| Is `trajectory` the join of `centroid` and `owner`? | **No** (table artifact) | **No** (`[T]` vs `[D, D, T]`) | **No** (`[T]` vs `[D, D, T]`) |
| What is the join of `centroid` and `owner`? | `centroid` | `centroidG` | `centroidC` |
| Does `centroid` determine `owner`? | **Yes** | **Yes** (`wc = 0 ↔ T live`) | **Yes** (`wc = 0 ↔ T live`) |
| Does `owner` determine `centroid`? | **No** | **No** (`[D]` vs `[D, D]`) | **No** (`[D]` vs `[D, B]`) |
| Do `counts` determine `owner` (all words)? | **Yes** (table artifact) | **No** (`[T, R]` vs `[R, T]`) | **No** (`[T, R]` vs `[R, T]`) |
| Do `counts` determine `owner` (legal words)? | n/a | **No** (`[T, D, R]` vs `[D, T, R]`) | **No** (`[T, D, R]` vs `[D, T, R]`) |
| Do `counts` determine `owner` (`{D, T}` words)? | n/a | **Yes** | **Yes** |
| Do `counts` determine `owner` (`{D, T, B}` words)? | n/a | **Yes** | **Yes** |
| Does `centroid` determine `history` on gfy's 3 witnesses? | **Yes** | **No** (`[D, B]` = `[B, D]`) | **Yes** (all 3 distinct) |
| Does `(counts, centroid)` determine `history`? | **No** | **No** (`[D, B]` vs `[B, D]`) | **No** (`[D, D, B]` vs `[D, B, D]`) |
| Matches gfy Coupling table on `[D, B]`, `[B, D]`, `[T]`? | **Yes** (by definition) | **No** (`[T]` only; obstruction proved) | **Yes** (all 3 + `[]`) |
| Reaches FreezeOrder `cLeftNest` `(1, 1, 2)/4`? | **Yes** (table entry) | **No** (proved unreachable) | **Yes** (`[D, B]`) |
| Matches WP 6.9 `Thirds` on all `D^(2n)`? | **No** (only `n = 0`) | **Yes** (all `n`) | **Yes** (all `n`) |
