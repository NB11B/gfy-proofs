# General centroid and owner

gfy's wire centroid and ternary owner are lookup tables. `DetMapGeneral.lean` replaces them with readouts computed from a construction and recomputes the Wire domain of the determination map.

## Definitions

- **chain**: the fans still live after running the word, from the root down.
- **centroidG**: the exact weights (a, b, unfinished) of that chain, reduced to lowest terms, in gfy's `Weight3`. `centroidG_eq_tree` proves it equals the weights of the explicit tree the chain builds.
- **ownerG**: `.none` if no T fan is live, otherwise the reduced shares of the mass T assigned. Under this recipe that is always `exactThirds 2 1 0` (`ownerOfChain_eq`). `ownerG_eq_tree` ties it to the tree.

### Recipe and modeling choices

- The word is read as live moves on one seed, forming a chain of nested fans with one prebound continuation (the shape in the paper's §10). The paper has no centroid or mass and says the moves imply no default continuation, so the roles come from gfy's recipe x = B(a, B(x, b)).
- D halves the open mass. One half is parked and the other continues. Parked halves alternate a, b, a, b by the number of live D fans above. This unrolls gfy's recurrence one D at a time; the order of the two halves is gfy's.
- T gives 2/3 of the open mass to a and 1/3 to b and closes it (gfy's cExactTernary). Ours: later splits continue inside T's first child and keep its owner, so they add leaves but move no mass.
- B moves no mass (paper §04). Ours: B puts a foreign hold on the innermost live fan; with no live fan it bonds the seed and constrains nothing; holds are never released.
- R closes the innermost live fan unless it is held (paper §10). A refused R changes nothing (paper §04).
- Ours: centroidG is reduced to lowest terms, so equal rational weights are equal values.
- Ours: ownerG is present iff a T fan is live and records the mass that T assigned, as reduced relative numerators in gfy's TernaryOwner type.

`chain_leaves` checks the paper's count 1 + d + 2t on the built tree. `return_restores` and `hold_blocks` check R and the hold.

| word | live chain | centroidG | ownerG | legal |
|---|---|---|---|---|
| (empty) | (none) | (0, 0, 1)/1 | none | yes |
| D | D | (1, 0, 1)/2 | none | yes |
| DD | DD | (2, 1, 1)/4 | none | yes |
| DDD | DDD | (5, 2, 1)/8 | none | yes |
| DDDD | DDDD | (10, 5, 1)/16 | none | yes |
| T | T | (2, 1, 0)/3 | exactThirds 2 1 0 | yes |
| DT | DT | (5, 1, 0)/6 | exactThirds 2 1 0 | yes |
| DDT | DDT | (2, 1, 0)/3 | exactThirds 2 1 0 | yes |
| DDDT | DDDT | (17, 7, 0)/24 | exactThirds 2 1 0 | yes |
| TD | TD | (2, 1, 0)/3 | exactThirds 2 1 0 | yes |
| DB | D | (1, 0, 1)/2 | none | yes |
| BD | D | (1, 0, 1)/2 | none | yes |
| TR | (none) | (0, 0, 1)/1 | none | yes |
| RT | T | (2, 1, 0)/3 | exactThirds 2 1 0 | no |
| TBR | T | (2, 1, 0)/3 | exactThirds 2 1 0 | no |

## Agreement with gfy

The two gfy files disagree about spelling. Coupling writes the binary nests as [D,B] and [B,D]. FreezeOrder counts the same nests as two D's and no B, and gfy's later WP 6.9 spells depth n as 2n D's. In the notation B(x, y), B is a midpoint, which FreezeOrder counts as D. In the paper B is a bond and moves no mass. No explanation of Coupling's spelling was found in gfy-proofs. `InverseBarycentric.lean` and the review it cites are not in the repository.

So literal agreement of the centroid on [D,B] and [B,D] is impossible for any semantics in which only D and T split, each D halving once. I kept the paper's meaning of B and did not fit a special rule for those two words.

- `agree_T`: [T]: centroidG and ownerG equal the table.
- `agree_owner`: ownerG equals the table on [D,B], [B,D] and [T].
- `agree_nil`: []: both equal the table's default, which is gfy's depth-0 state.
- `named_trees_agree`: The four trees named in FreezeOrder compute all four fields (centroid, exponent, owner, counts) of cLeftNest, cRightNest, cUnfinishedD1 and cExactTernary.
- `table_agrees_with_named_trees`: The table's three entries equal the trees its comments name.
- `freeze_agree`: conOf [D,D] = cUnfinishedD1 and conOf [T] = cExactTernary, all four fields, using the words FreezeOrder's own counts prescribe.
- `freeze_right_agree`: conOf [D,D] also equals cRightNest, which has the same four fields as cUnfinishedD1.
- `agree_BD_via_freeze`: centroidG [D,D] equals the table value for [B,D].
- `thirds_agree`: For every n, the word D^(2n) (gfy WP 6.9) gives gfy's Thirds state n and no owner.
- `obstruction`: No readout whose denominator divides 2^#D · 3^#T can match the table on [D,B] or [B,D].
- `disagree_B`: centroidG is (1,0,1)/2 on both [D,B] and [B,D], so it differs from the table there.
- `left_nest_unreachable`: No word has centroidG (1,1,2)/4, the value of cLeftNest. That construction is covered only by the tree semantics.

## Key findings

| question | table version | general version |
|---|---|---|
| Is the trajectory the join of centroid and owner? | No ([D], [R]) | No ([T], [D,D,T]) (`WireG.trajectory_not_join`) |
| Does the centroid determine the owner? | Yes | Yes: unfinished mass is 0 exactly when a T is live (`WireG.centroid_det_owner`) |
| Does the owner determine the centroid? | No | No ([D], [D,D]) |
| Do the counts determine the owner? | Yes | No ([T,R], [R,T]; also the legal pair [T,D,R], [D,T,R]) |
| Is the centroid the join of centroid and owner? | Yes | Yes (`WireG.centroid_is_join`) |
| On gfy's three words, does the centroid determine the history? | Yes | No, because [D,B] and [B,D] now coincide |

The loss of counts → owner comes from R. It persists on words with no refused move (`LegalG`). On words over D and T only, the counts do determine the owner through the number of T's (`SplitG`).

gfy's own freeze-order separations survive: [D,D] and [T] share the 2:1 ratio and differ in owner (`WireG.ratio_not_det_owner`), and the owner does not fix the centroid.

### Sensitivity

- If the owner instead stored the whole centroid whenever a T is live (`ownerAlt`), the centroid would still determine it and the counts still would not.
- If the centroid kept its unreduced denominator (`centroidRaw`), it would still determine the owner.
- Because T closes the open mass, the centroid depends only on the D fans above the first T and on whether a T follows (`front_det_centroid`). An even number of D's followed by T always gives (2/3, 1/3, 0) (`even_prefix_T`). This follows from reading T as gfy's exact fixed point. A recipe in which T leaves mass open would not reproduce gfy's [T].

## Changed arrows

Of the 306 cells shared with the table version, 2 changed, certified by `changed_exact`:

- endpoint → owner became endpoint ↛ ownerG (separating pair [.T, .R], [.R, .T]).
- counts → owner became counts ↛ ownerG (separating pair [.T, .R], [.R, .T]).

The other 304 cells keep their value, although the reasons and witnesses differ. In particular the direct arrow counts → owner is gone, and viewsG → ownerG holds because ownerG takes only two values. The new node `chain` sits between history and centroidG. The general and table readouts are incomparable in both directions (`WireG.centroidG_not_det_table` and the three theorems after it).

## WireG: Wire histories with general centroid and owner

Domain: All finite words over {D, T, B, R}, the same domain as DeterminationMap.Wire. A refused R leaves the chain unchanged.

19 nodes, 80 arrows, 262 non-arrows, 0 open. Certificate: `DetMapGeneral.WireG.matrix_sound`.

| new node | meaning |
|---|---|
| centroidG | general centroid: reduced exact weights of the live chain |
| ownerG | general ternary ownership record of the live chain |
| ratioG | gfy's 2:1 ratio frame applied to centroidG |
| viewsG | (ratioG, whether ownerG is present, hasD) |
| chain | the live fans from the root down (D or T each) |

All other nodes and the arrows between them are reused from `DeterminationMap.Wire`.

```mermaid
graph TD
  history["history = trajectory = bits"]
  tail["tail"]
  endpoint["endpoint = counts"]
  len["len"]
  centroidG["centroidG"]
  ownerG["ownerG"]
  ratioG["ratioG"]
  head["head"]
  startsD["startsD"]
  numD["numD"]
  numT["numT"]
  hasD["hasD"]
  splits["splits"]
  splitGain["splitGain"]
  viewsG["viewsG"]
  chain["chain"]
  history --> tail
  history --> endpoint
  history --> head
  history --> splits
  history --> viewsG
  history --> chain
  endpoint --> len
  endpoint --> numD
  endpoint --> numT
  endpoint --> splitGain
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
  chain --> centroidG
```

- Top: history. Bottom: none (minimal: tail, len, ownerG, ratioG, startsD, numT, hasD, splitGain).
- Incomparable pairs of classes: 86. Largest antichain: tail, len, centroidG, head, numD, numT, splitGain, viewsG.
- Longest chain: history → endpoint → numD → hasD.

Matrix (row determines column):

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 history | · | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → |
| 2 trajectory | → | · | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → |
| 3 bits | → | → | · | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → |
| 4 tail | × | × | × | · | × | × | × | × | × | × | × | × | × | × | × | × | × | × | × |
| 5 endpoint | × | × | × | × | · | → | → | × | × | × | × | × | → | → | → | × | → | × | × |
| 6 counts | × | × | × | × | → | · | → | × | × | × | × | × | → | → | → | × | → | × | × |
| 7 len | × | × | × | × | × | × | · | × | × | × | × | × | × | × | × | × | × | × | × |
| 8 centroidG | × | × | × | × | × | × | × | · | → | → | × | × | × | × | × | × | × | × | × |
| 9 ownerG | × | × | × | × | × | × | × | × | · | × | × | × | × | × | × | × | × | × | × |
| 10 ratioG | × | × | × | × | × | × | × | × | × | · | × | × | × | × | × | × | × | × | × |
| 11 head | × | × | × | × | × | × | × | × | × | × | · | → | × | × | × | × | × | × | × |
| 12 startsD | × | × | × | × | × | × | × | × | × | × | × | · | × | × | × | × | × | × | × |
| 13 numD | × | × | × | × | × | × | × | × | × | × | × | × | · | × | → | × | × | × | × |
| 14 numT | × | × | × | × | × | × | × | × | × | × | × | × | × | · | × | × | × | × | × |
| 15 hasD | × | × | × | × | × | × | × | × | × | × | × | × | × | × | · | × | × | × | × |
| 16 splits | × | × | × | × | × | × | × | × | × | × | × | × | → | → | → | · | → | × | × |
| 17 splitGain | × | × | × | × | × | × | × | × | × | × | × | × | × | × | × | × | · | × | × |
| 18 viewsG | × | × | × | × | × | × | × | × | → | → | × | × | × | × | → | × | × | · | × |
| 19 chain | × | × | × | × | × | × | × | → | → | → | × | × | × | × | × | × | × | × | · |

## LegalG: Words with no refused move

Domain: Words over {D, T, B, R} in which every R closes a live, unheld fan. Restriction of WireG; a focused set of ten nodes.

10 nodes, 21 arrows, 69 non-arrows, 0 open. Certificate: `DetMapGeneral.LegalG.matrix_sound`.

```mermaid
graph TD
  history["history"]
  counts["counts"]
  numD["numD"]
  numT["numT"]
  hasD["hasD"]
  splits["splits"]
  chain["chain"]
  centroidG["centroidG"]
  ownerG["ownerG"]
  ratioG["ratioG"]
  history --> counts
  history --> splits
  history --> chain
  counts --> numD
  counts --> numT
  numD --> hasD
  splits --> numD
  splits --> numT
  chain --> centroidG
  centroidG --> ownerG
  centroidG --> ratioG
```

- Top: history. Bottom: none (minimal: numT, hasD, ownerG, ratioG).
- Incomparable pairs of classes: 24. Largest antichain: counts, splits, ownerG, ratioG.
- Longest chain: history → counts → numD → hasD.

## SplitG: Words over D and T only

Domain: Words over {D, T} only. Every such word is legal (legalFrom_splits). Restriction of WireG; a focused set of ten nodes.

10 nodes, 35 arrows, 55 non-arrows, 0 open. Certificate: `DetMapGeneral.SplitG.matrix_sound`.

```mermaid
graph TD
  history["history = splits = chain"]
  counts["counts"]
  numD["numD"]
  numT["numT"]
  hasD["hasD"]
  centroidG["centroidG"]
  ownerG["ownerG"]
  ratioG["ratioG"]
  history --> counts
  history --> centroidG
  counts --> numD
  counts --> numT
  numD --> hasD
  numT --> ownerG
  centroidG --> ownerG
  centroidG --> ratioG
```

- Top: history. Bottom: none (minimal: hasD, ownerG, ratioG).
- Incomparable pairs of classes: 13. Largest antichain: numD, numT, centroidG.
- Longest chain: history → counts → numD → hasD.

## Verification

`compile_detmap_general.sh` compiles the file standalone. 212 theorems, 0 `sorry`, no `native_decide`. Across all 819 constants the only axioms are `propext`, `Classical.choice` and `Quot.sound`. `detmap-general.json` lists the proof chain or separating pair for every cell.
