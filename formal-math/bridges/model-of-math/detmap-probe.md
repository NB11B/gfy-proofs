# B-position probes and the two centroids

**Date:** 2026-12-29
**Lean module:** `DetMapProbe.lean`
**Companions:** `DetMapGeneral.lean` (paper semantics, B is a bond), `DetMapCoupling.lean` (Coupling semantics, B halves).

## Question

On the full Wire domain, the paper map and the Coupling map have identical 19 × 19 determination matrices, although neither centroid determines the other. The hypothesis was that this is a matter of resolution: the node set does not probe B-containing words finely enough. The prediction was that adding nodes that read where B sits would make the two centroids' profiles differ.

## Profiles

The profile of a readout X relative to a node set N is the pair of sets (nodes of N that X determines, nodes of N that determine X). `SameProfile` states this.

- `same_kernel_same_profile`: if X and Y have the same kernel (each determines the other), they have the same profile relative to every node set.
- The converse fails (`profile_not_determine_kernel`). Before any probe is added, the profile of `centroidG` in the paper map and the profile of `centroidC` in the Coupling map agree index by index (`listed_probes_profiles_agree` with the bound 19, i.e. `CorrProfileEqUpTo 19`), but the kernels differ: neither centroid determines the other (`centroids_different_kernels`, from `WireC.centroidG_not_det_centroidC`).

"Corresponding profile" compares the two maps index by index. Indices 0–6, 10–16 and 19–25 name literally the same function in both lists. Slots 8, 9, 17 and 18 (owner, ratio, views, chain) correspond by role, since they are defined through the respective semantics.

## Probe nodes

All probes are functions of the written word and are identical in both maps.

| index | node | meaning |
|---|---|---|
| 19 | numB | number of B letters |
| 20 | firstB | index of the first B, or none |
| 21 | bPositions | indices of all B letters |
| 22 | bContext | for each B, its index and the preceding letter |
| 23 | rewriteBD | the word with every B replaced by D |
| 24 | skeleton | the word with its trailing B's removed (`dropTrailB`) |
| 25 | rewriteTail | (rewriteBD, the word without its first letter) |

The first five are the suggested probes. They record where B is written, but not how B interacts with Return. The last two were chosen from the semantics:

- Under the paper semantics a trailing B changes nothing in the live chain (`chain_dropTrailB`), so the skeleton determines `chain` and hence `centroidG`. Under Coupling a trailing B is a live halving, so the skeleton does not determine `centroidC`.
- Under Coupling a leading B acts exactly like a leading D (`centroidC_leading_B_eq_D`, for every suffix). `rewriteTail` identifies exactly the pairs that differ only by a leading D versus B, so it determines `centroidC`. Under the paper semantics a leading B does nothing, so `rewriteTail` does not determine `centroidG`.

Note: the node `tail` of the map is the tail of the trajectory, not the tail of the word. `rewriteTail` uses the tail of the word.

## Result

The prediction holds, but not with the suggested probes.

- With only the five suggested probes added (26 nodes restricted to indices below 24), the corresponding profiles still agree (`listed_probes_profiles_agree`). None of the five determines either centroid, and neither centroid determines any of them (`listed_probe_not_det`, `centroid_not_det_listed_probe`).
- With `skeleton` added, `skeleton → centroidG` holds and `skeleton → centroidC` fails, witness `[]` and `[B]` (`skeleton_det_centroidG`, `skeleton_not_det_centroidC`). The profiles differ (`skeleton_separates_profiles`).
- With `rewriteTail` added, `rewriteTail → centroidC` holds and `rewriteTail → centroidG` fails, witness `[D]` and `[B]` (`rewriteTail_det_centroidC`, `rewriteTail_not_det_centroidG`, `rewriteTail_separates_profiles`).

So each semantics has its own separating probe, in the "determines the centroid" direction. No probe is determined by either centroid.

### Minimality

Among the five suggested single probes, none separates. `skeleton` is minimal in a different sense: it is the paper live-chain information with the irrelevant trailing B's dropped, and it is coarser than the history. It is not claimed to be the coarsest possible separating probe among all functions.

## Matrices

Each extended map has 26 nodes.

| map | arrows | non-arrows | open | certificate |
|---|---:|---:|---:|---|
| WireGP (paper) | 125 | 525 | 0 | `WireGP.matrix_sound` |
| WireCP (Coupling) | 124 | 526 | 0 | `WireCP.matrix_sound` |

The original 19 × 19 block is unchanged (`old_block_unchanged`). Exactly 7 of the 650 cells differ (`changed_cells`):

| source | target (paper / Coupling) | paper | Coupling |
|---|---|---|---|
| rewriteBD | ownerG / ownerC | non-arrow | arrow |
| skeleton | centroidG / centroidC | arrow | non-arrow |
| skeleton | ratioG / ratioC | arrow | non-arrow |
| skeleton | viewsG / viewsC | arrow | non-arrow |
| skeleton | chain / chainC | arrow | non-arrow |
| rewriteTail | centroidG / centroidC | non-arrow | arrow |
| rewriteTail | ratioG / ratioC | non-arrow | arrow |

## Exact relation

- `centroidG_eq_centroidC_chainWord`: for every word, `centroidG w = centroidC (chainWord w)`, where `chainWord w` writes the paper live chain as a word of D and T. So the paper centroid is the Coupling centroid evaluated on the paper live chain.
- `no_tau_centroidC_eq_centroidG_comp`: there is no word transformation τ with `centroidC w = centroidG (τ w)` for all w, because `centroidC [D, B] = (1,1,2)/4` is never a value of `centroidG` (`left_nest_unreachable`).
- `centroidC_leading_B_eq_D`: for every suffix s, `centroidC (B :: s) = centroidC (D :: s)`.
- `ownerG_leading_eq`: for every suffix s, `ownerG (B :: s) = ownerG (D :: s)`.

## Verification

`./build_all.sh` passes: 35 Lean files, 2,465 theorems, 0 sorry, only propext, Classical.choice and Quot.sound. `DetMapProbe.lean` has 230 theorems. Every non-arrow cell has an explicit separating pair through the `matrix_sound` certificates.
