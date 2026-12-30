# Determination map

A map of what determines what among the constructions formalized in these bridges. It records proved relations and makes no predictions.

- **Node.** A function out of one fixed domain.
- **Arrow A → B.** B is determined by A: B = f ∘ A for some f (`DeterminationMap.det_iff_comp`).
- **Non-arrow A ↛ B.** An explicit pair x, y with A x = A y and B x ≠ B y.
- **Equivalence.** Arrows both ways, shown as `a = b`.
- **Join.** The least upper bound in information, which is the joint readout (A, B).

**Scope.** Which domains and nodes appear, the restrictions on some domains, and the fixed parameters are Grok Bot's modeling choices, not claims of the paper. An arrow holds only on its own domain. Nodes on different domains are linked only through the proved encodings listed below.

Every cell is certified in `DeterminationMap.lean` by the domain's `matrix_sound` theorem. `determination-map.json` gives, for each cell, the chain of proofs or the separating pair. `detmap_check.py` checks that the JSON matches the Lean tables.

## Totals

16 domains, 134 nodes, 1258 ordered pairs of distinct nodes: **441 arrows, 817 non-arrows, 0 open**.

| domain | nodes | arrows | non-arrows | open |
|---|---|---|---|---|
| Wire | 18 | 76 | 230 | 0 |
| Route | 17 | 102 | 170 | 0 |
| ShortestRouteOnly | 6 | 15 | 15 | 0 |
| DTX | 4 | 4 | 8 | 0 |
| Graph | 14 | 44 | 138 | 0 |
| Freeze | 6 | 16 | 14 | 0 |
| Thirds | 7 | 31 | 11 | 0 |
| Cmp | 9 | 21 | 51 | 0 |
| Records | 7 | 11 | 31 | 0 |
| Trials | 6 | 8 | 22 | 0 |
| Cost | 5 | 5 | 15 | 0 |
| Shadows | 6 | 17 | 13 | 0 |
| Parse | 7 | 19 | 23 | 0 |
| Donor | 5 | 9 | 11 | 0 |
| Poly | 9 | 32 | 40 | 0 |
| Spectra | 8 | 31 | 25 | 0 |

165 arrows are proved directly and the rest follow by transitivity. 154 of the direct arrows name an explicit decoder. The other 11 prove that equal values of A force equal values of B, and a decoder exists by choice.

## Main findings

1. **The trajectory is not the join of centroid and owner.** It determines both (`Wire.trajectory_upper_bound`), but [D] and [R] have the same centroid and the same owner (`Wire.trajectory_not_join`). gfy's `trajectory_strictly_refines_both` proves the upper bound and two separations, one for owner together with counts and one for the 2:1 ratio. It does not claim a join, and it gives no pair on which the centroid itself agrees.
2. **On wires, the centroid determines the owner**, so their join is the centroid itself (`Wire.centroid_is_join`). The same holds on gfy's four named constructions in the Freeze domain.
3. **The count vector determines the owner on wires**, because the counts (0, 1, 0, 0) single out [T]. The header comment of `PredictedBridges.lean` says "the ternary ownership is not known from the count readout". That sentence is wrong. No theorem in that file states it.
4. **gfy's wire centroid and owner are lookup tables.** The centroid is defined for [D,B], [B,D] and [T], and the owner only for [T]. Every other word gets a default. On those three words alone the centroid determines the whole history (`Wire.centroid_on_witnesses`), so the separation in finding 1 relies on words outside the table. Findings 1–3 describe these tables.
5. **The main domain has one top and no bottom.** History, trajectory and bit code are equivalent, and so are the trajectory's endpoint and the count vector. 74 pairs of classes are incomparable, and up to eight classes are mutually incomparable. The counts, the centroid, the first letter, the D/T subsequence and the tail are independent branches.
6. **Restricting a domain creates arrows.** Over all D/T words the leaf count does not determine the (D, T) counts. Over shortest words it does.
7. **Joins that exist.** Gain and length join to the (D, T) counts. Receipts and bonds join to the state key. Total and difference join to the comparator inputs. Hit count and value join to the tally. Separately, a D/T word is shortest exactly when it has at most one D.
8. **In the live graph**, with the two seeds fixed, receipts determine the live set. The bare move word of a legal history determines the allocator but not the leaf count. The longest chain is history → forest → key → receipts → diff → sign → verdict.
9. **Order matters once X is added.** With D and T the counts determine the value reached. With the doubling move X they do not.
10. **gln objects.** Power sums, roots, probes and the polynomial form one class. The unordered spectrum, (trace, determinant), gln's character sequence and the weighted D/T totals form another. The full shadow equals the live set and the coarse shadow equals the leaf count.

"Coarse" and "full" shadows are gln shadow flags applied in `AssumedShadow`. X is a routing extension from `ShortestRouteBlockers`. Neither is in the paper.

## Wire: Wire histories (main domain)

Domain (`Hist`): All finite words over {D, T, B, R} (gfy's List Op), including the empty word and words no live graph could execute.

Choices: gfy's centroid and owner on wires are lookup tables defined for [D,B], [B,D] and [T]; every other word gets the default value.

76 arrows, 230 non-arrows, 0 open. Certificate: `DeterminationMap.Wire.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| history | the ordered history itself | gfy-proofs ShadowsSpace001Coupling (ported in ReadoutHistory) |
| trajectory | gfy's barycentric trajectory forwardTrajectory | gfy-proofs ShadowsSpace001Coupling (ported in ReadoutHistory) |
| bits | two-bit code of each letter (AssumedCircuit.opBits) | AssumedCircuit |
| tail | trajectory without its first point | FrontierMultOne.trajectory_drop_one |
| endpoint | last point of the trajectory (step, scaled counts) | introduced here |
| counts | unordered count vector countVec | gfy-proofs ShadowsSpace001Coupling (ported in ReadoutHistory) |
| len | number of letters | introduced here |
| centroid | dyadicCentroidOfWire (table over three words) | gfy-proofs ShadowsSpace001Coupling (ported in ReadoutHistory) |
| owner | ternaryOwnerOfWire (table over one word) | gfy-proofs ShadowsSpace001Coupling (ported in ReadoutHistory) |
| ratio | 2:1 ratio frame ratioReadout | gfy ratioTwoToOne as Boolean (ReadoutHistory) |
| head | first letter | introduced here |
| startsD | whether the history starts with D | ClassicalShadows.startsD |
| numD | number of D letters | introduced here |
| numT | number of T letters | introduced here |
| hasD | whether any D occurs | ClassicalShadows.gfyViews 2 |
| splits | the D and T letters in order | introduced here |
| splitGain | d + 2t over the D and T letters only; B and R ignored | introduced here (Theorem 1 weights) |
| views | the three gfy views (ratio, has owner, has D) read together | ClassicalShadows.gfyViews |

```mermaid
graph TD
  history["history = trajectory = bits"]
  tail["tail"]
  endpoint["endpoint = counts"]
  len["len"]
  centroid["centroid"]
  owner["owner"]
  ratio["ratio"]
  head["head"]
  startsD["startsD"]
  numD["numD"]
  numT["numT"]
  hasD["hasD"]
  splits["splits"]
  splitGain["splitGain"]
  views["views"]
  history --> tail
  history --> endpoint
  history --> centroid
  history --> head
  history --> splits
  history --> views
  endpoint --> len
  endpoint --> owner
  endpoint --> numD
  endpoint --> numT
  endpoint --> splitGain
  centroid --> owner
  centroid --> ratio
  head --> startsD
  numD --> hasD
  splits --> numD
  splits --> numT
  splits --> splitGain
  views --> owner
  views --> ratio
  views --> hasD
```

- Equivalence classes: history = trajectory = bits; endpoint = counts
- Top: history. Bottom: none (minimal: tail, len, owner, ratio, startsD, numT, hasD, splitGain).
- Incomparable pairs of classes: 74. Largest antichain: tail, len, centroid, head, numD, numT, splitGain, views.
- Longest chain: history → endpoint → numD → hasD.
- trajectory is not the join of centroid and owner (`trajectory_not_join`). The trajectory determines both, but [D] and [R] share centroid and owner.
- centroid is the join of centroid and owner (`centroid_is_join`). The join of centroid and owner is the centroid, since the centroid already determines the owner.
- (numD, numT) determines splitGain (`numD_numT_gain`).
- (centroid, hasD) determines views (`centroid_hasD_views`).
- (counts, views) does not determine history (`counts_views_not_history`).
- (counts, tail) does not determine history (`counts_tail_not_history`).
- On gfy's three witness histories alone, the centroid determines the history (`centroid_on_witnesses`).

Matrix (row determines column; columns numbered in row order):

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 history | · | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → |
| 2 trajectory | → | · | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → |
| 3 bits | → | → | · | → | → | → | → | → | → | → | → | → | → | → | → | → | → | → |
| 4 tail | × | × | × | · | × | × | × | × | × | × | × | × | × | × | × | × | × | × |
| 5 endpoint | × | × | × | × | · | → | → | × | → | × | × | × | → | → | → | × | → | × |
| 6 counts | × | × | × | × | → | · | → | × | → | × | × | × | → | → | → | × | → | × |
| 7 len | × | × | × | × | × | × | · | × | × | × | × | × | × | × | × | × | × | × |
| 8 centroid | × | × | × | × | × | × | × | · | → | → | × | × | × | × | × | × | × | × |
| 9 owner | × | × | × | × | × | × | × | × | · | × | × | × | × | × | × | × | × | × |
| 10 ratio | × | × | × | × | × | × | × | × | × | · | × | × | × | × | × | × | × | × |
| 11 head | × | × | × | × | × | × | × | × | × | × | · | → | × | × | × | × | × | × |
| 12 startsD | × | × | × | × | × | × | × | × | × | × | × | · | × | × | × | × | × | × |
| 13 numD | × | × | × | × | × | × | × | × | × | × | × | × | · | × | → | × | × | × |
| 14 numT | × | × | × | × | × | × | × | × | × | × | × | × | × | · | × | × | × | × |
| 15 hasD | × | × | × | × | × | × | × | × | × | × | × | × | × | × | · | × | × | × |
| 16 splits | × | × | × | × | × | × | × | × | × | × | × | × | → | → | → | · | → | × |
| 17 splitGain | × | × | × | × | × | × | × | × | × | × | × | × | × | × | × | × | · | × |
| 18 views | × | × | × | × | × | × | × | × | → | → | × | × | × | × | → | × | × | · |

## Route: Shortest routing on D/T words

Domain (`Word`): All finite D/T words (ShortestRoute.Word), read as paths from one seed.

Choices: The chain forest continues on the first exit of each fan (Prereg001Graph's encoding of Theorem 1).

102 arrows, 170 non-arrows, 0 open. Certificate: `DeterminationMap.Route.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| word | the D/T word | ShortestRoute |
| path | path out of the seed in the leaf-count graph (seedEquiv) | ShortestRoute |
| chainForest | forest built by executing the word as a chain from one seed | Prereg001Graph.chain |
| counts | (number of D, number of T) | ShortestRoute |
| bag | multiset of moves | introduced here |
| numD | number of D | ShortestRoute |
| numT | number of T | ShortestRoute |
| len | length of the word | ShortestRoute |
| chainFans | number of receipts in the chain forest (= length of a maximal return run) | Prereg001Graph (N03) |
| gainN | leaves added | ShortestRoute |
| leafN | leaf count 1 + d + 2t | ShortestRoute (Theorem 1) |
| chainLeaves | leaf count of the chain forest | FanForestKnowsAt.Splits.count_eq |
| canon | canonical shortest word T^q D^r for the same gain | ShortestRoute (Theorem 1) |
| distN | shortest-route distance from 1 to the leaf count | ShortestRoute |
| odd | parity of the gain | FrontierBIncrement.nD_parity |
| isShortest | whether the word is shortest for its gain | FrontierMultOne.Shortest |
| routes | number of D/T words with the same gain | FrontierBIncrement.words |

```mermaid
graph TD
  word["word = path = chainForest"]
  counts["counts = bag"]
  numD["numD"]
  numT["numT"]
  len["len = chainFans"]
  gainN["gainN = leafN = chainLeaves = canon"]
  distN["distN"]
  odd["odd"]
  isShortest["isShortest"]
  routes["routes"]
  word --> counts
  counts --> numD
  counts --> numT
  counts --> len
  counts --> gainN
  numD --> odd
  numD --> isShortest
  gainN --> distN
  gainN --> odd
  gainN --> routes
```

- Equivalence classes: word = path = chainForest; counts = bag; len = chainFans; gainN = leafN = chainLeaves = canon
- Top: word. Bottom: none (minimal: numT, len, distN, odd, isShortest, routes).
- Incomparable pairs of classes: 23. Largest antichain: numT, len, distN, odd, isShortest, routes.
- Longest chain: word → counts → numD → odd.
- counts is the join of gainN and len (`counts_join_gain_len`). Gain and length together determine the (D, T) counts.
- counts is the join of numD and numT (`counts_join_numD_numT`). Definitional.

## ShortestRouteOnly: Shortest D/T words only

Domain (`SW`): Only D/T words of minimal length for their gain (FrontierMultOne.Shortest).

Choices: Included to show that restricting a domain creates arrows.

15 arrows, 15 non-arrows, 0 open. Certificate: `DeterminationMap.ShortestRouteOnly.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| word | the word | ShortestRoute |
| counts | (number of D, number of T) | ShortestRoute |
| leafN | leaf count | ShortestRoute |
| len | length | ShortestRoute |
| distN | shortest distance ⌈gain/2⌉ | ShortestRoute |
| numT | number of T | ShortestRoute |

```mermaid
graph TD
  word["word"]
  counts["counts = leafN"]
  len["len = distN"]
  numT["numT"]
  word --> counts
  counts --> len
  counts --> numT
```

- Equivalence classes: counts = leafN; len = distN
- Top: word. Bottom: none (minimal: len, numT).
- Incomparable pairs of classes: 1. Largest antichain: len, numT.
- Longest chain: word → counts → len.

## DTX: Routing with the doubling move X

Domain (`XW`): All finite words over D, T and X (n → 2n), executed from 1.

Choices: X is an extension made for routing in ShortestRouteBlockers; it is not one of the paper's four operators.

4 arrows, 8 non-arrows, 0 open. Certificate: `DeterminationMap.DTX.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| word | the word | ShortestRouteBlockers |
| counts | (number of D, T, X) | introduced here |
| len | length | ShortestRouteBlockers |
| value | value reached from 1 | ShortestRouteBlockers |

```mermaid
graph TD
  word["word"]
  counts["counts"]
  len["len"]
  value["value"]
  word --> counts
  word --> value
  counts --> len
```

- Equivalence classes: none with more than one node
- Top: word. Bottom: none (minimal: len, value).
- Incomparable pairs of classes: 2. Largest antichain: counts, value.
- Longest chain: word → counts → len.

## Graph: Live graph: addressed histories

Domain (`LH`): All legal histories of addressed D, T, B, R moves starting from the two seeds 0 and 1.

Choices: Two seeds (needed for the signed readout), ports (0, 1), and the fixed guard query R(0; [2,3]). The joint readout of both port counts is left out: that it determines the total leaf count was not formalized.

44 arrows, 138 non-arrows, 0 open. Certificate: `DeterminationMap.Graph.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| history | the addressed history | FanForestKnowsAt |
| bare | bare move kinds (Move.kind) | FanForestKnowsAt |
| forest | literal final forest, with allocator and list order | FanForestKnowsAt |
| alloc | next fresh address | FanForestKnowsAt |
| key | state key (L, F, B), ignoring allocator and order | Prereg001Graph.stateKey (§A.1) |
| receipts | receipts F of the state key | FanForestKnowsAt / stateKey |
| live | live set L | FanForestKnowsAt / stateKey |
| bonds | bond set B | FanForestKnowsAt / stateKey |
| leafN | leaf count | FanForestKnowsAt |
| port0 | leaf count below port 0 | FanForestKnowsAt |
| diff | signed readout \|P\| − \|N\| on ports 0, 1 | FanForestKnowsAt (§02) |
| sign | three-way sign from two comparators | ComparatorModel.laneSign |
| verdict | comparator verdict on ports 0, 1 | ComparatorModel.laneVerdict |
| guard | whether R(0; [2,3]) is enabled | FanForestKnowsAt |

```mermaid
graph TD
  history["history"]
  bare["bare"]
  forest["forest"]
  alloc["alloc"]
  key["key"]
  receipts["receipts"]
  live["live"]
  bonds["bonds"]
  leafN["leafN"]
  port0["port0"]
  diff["diff"]
  sign["sign"]
  verdict["verdict"]
  guard["guard"]
  history --> bare
  history --> forest
  bare --> alloc
  forest --> alloc
  forest --> key
  key --> receipts
  key --> bonds
  key --> guard
  receipts --> live
  receipts --> port0
  receipts --> diff
  live --> leafN
  diff --> sign
  sign --> verdict
```

- Equivalence classes: none with more than one node
- Top: history. Bottom: none (minimal: alloc, bonds, leafN, port0, verdict, guard).
- Incomparable pairs of classes: 47. Largest antichain: bare, live, bonds, port0, diff, guard.
- Longest chain: history → forest → key → receipts → diff → sign → verdict.
- key is the join of receipts and bonds (`key_join`). With the seeds fixed, receipts and bonds determine the whole state key.

## Freeze: Freeze-order constructions

Domain (`Fin 4`): The four constructions named in gfy's ShadowsSpace001FreezeOrder (cLeftNest, cRightNest, cUnfinishedD1, cExactTernary).

Choices: Restricted to gfy's named constructions. On the unrestricted record type the fields vary independently, so every cross-field arrow here would disappear.

16 arrows, 14 non-arrows, 0 open. Certificate: `DeterminationMap.Freeze.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| whole | the construction record | gfy-proofs ShadowsSpace001FreezeOrder |
| centroid | dyadic centroid | gfy-proofs ShadowsSpace001FreezeOrder |
| owner | ternary owner | gfy-proofs ShadowsSpace001FreezeOrder |
| counts | op counts | gfy-proofs ShadowsSpace001FreezeOrder |
| expo | dyadic exponent | gfy-proofs ShadowsSpace001FreezeOrder |
| ratio | 2:1 ratio frame | gfy-proofs ShadowsSpace001FreezeOrder |

```mermaid
graph TD
  whole["whole = centroid"]
  owner["owner = counts = expo"]
  ratio["ratio"]
  whole --> owner
  whole --> ratio
```

- Equivalence classes: whole = centroid; owner = counts = expo
- Top: whole. Bottom: none (minimal: owner, ratio).
- Incomparable pairs of classes: 1. Largest antichain: owner, ratio.
- Longest chain: whole → owner.

## Thirds: Unfinished thirds by depth

Domain (`ℕ`): All depths n of gfy's unfinished-thirds recursion.

31 arrows, 11 non-arrows, 0 open. Certificate: `DeterminationMap.Thirds.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| depth | depth n | gfy-proofs ShadowsSpace001Thirds (ported in Prereg001Other) |
| st | state (a, b, u) | gfy-proofs ShadowsSpace001Thirds (ported in Prereg001Other) |
| aN | a | gfy-proofs ShadowsSpace001Thirds (ported in Prereg001Other) |
| bN | b | gfy-proofs ShadowsSpace001Thirds (ported in Prereg001Other) |
| uN | unfinished numerator u (constant 1) | gfy-proofs ShadowsSpace001Thirds (ported in Prereg001Other) |
| den | denominator 4^n | gfy-proofs ShadowsSpace001Thirds (ported in Prereg001Other) |
| ratio | 2:1 ratio frame | gfy-proofs ShadowsSpace001Thirds (ported in Prereg001Other) |

```mermaid
graph TD
  depth["depth = st = aN = bN = den"]
  uN["uN"]
  ratio["ratio"]
  depth --> ratio
  ratio --> uN
```

- Equivalence classes: depth = st = aN = bN = den
- Top: depth. Bottom: uN.
- Incomparable pairs of classes: 0. Largest antichain: depth.
- Longest chain: depth → ratio → uN.

## Cmp: Comparator inputs and signed lanes

Domain (`In`): All pairs (P, Q) of natural numbers, read both as comparator inputs and as signed lanes.

Choices: Putting comparator inputs and signed lanes on one domain follows ComparatorModel's lane extension.

21 arrows, 51 non-arrows, 0 open. Certificate: `DeterminationMap.Cmp.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| inputs | inputs (P, Q) | ComparatorModel (§10) |
| left | P | ComparatorModel (§10) |
| right | Q | ComparatorModel (§10) |
| total | P + Q | FrontierBUnique (§02) |
| diff | P − Q | FrontierBUnique (§02) |
| sign | sign of P − Q | introduced here |
| railA | exit of rail A after a maximal run (the verdict) | ComparatorModel (§10) |
| railB | exit of rail B | ComparatorModel (§10) |
| rails | both exits | ComparatorModel (§10) |

```mermaid
graph TD
  inputs["inputs"]
  left["left"]
  right["right"]
  total["total"]
  diff["diff"]
  sign["sign"]
  railA["railA = railB = rails"]
  inputs --> left
  inputs --> right
  inputs --> total
  inputs --> diff
  diff --> sign
  sign --> railA
```

- Equivalence classes: railA = railB = rails
- Top: inputs. Bottom: none (minimal: left, right, total, railA).
- Incomparable pairs of classes: 12. Largest antichain: left, right, total, diff.
- Longest chain: inputs → diff → sign → railA.
- inputs is the join of total and diff (`inputs_join`). Total and difference determine both inputs.
- inputs is the join of left and right (`inputs_join_sides`). Definitional.

## Records: Classical-shadow estimates from records

Domain (`RS`): All finite lists of single-qubit measurement records.

Choices: Estimates are taken for the fixed axis 2 (Z).

11 arrows, 31 non-arrows, 0 open. Certificate: `DeterminationMap.Records.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| recs | list of measurement records | ClassicalShadows |
| lanes | signed-lane tally on axis 2 | ClassicalShadows |
| hitsN | number of records on axis 2 | introduced here |
| val | \|P\| − \|N\| of the tally | ClassicalShadows |
| estSum | sum of per-record estimates | ClassicalShadows |
| len | number of records N | ClassicalShadows |
| estimate | empirical estimate 3(\|P\| − \|N\|)/N | ClassicalShadows |

```mermaid
graph TD
  recs["recs"]
  lanes["lanes"]
  hitsN["hitsN"]
  val["val = estSum"]
  len["len"]
  estimate["estimate"]
  recs --> lanes
  recs --> len
  recs --> estimate
  lanes --> hitsN
  lanes --> val
```

- Equivalence classes: val = estSum
- Top: recs. Bottom: none (minimal: hitsN, val, len, estimate).
- Incomparable pairs of classes: 8. Largest antichain: hitsN, val, len, estimate.
- Longest chain: recs → lanes → hitsN.
- lanes is the join of hitsN and val (`lanes_join`). Hit count and value determine the tally.
- (val, len) determines estimate (`estimate_of_val_len`).

## Trials: One randomized measurement

Domain (`Trial`): All 36 trials (hidden eigenstate, chosen axis, hidden coin) of ClassicalShadows.

8 arrows, 22 non-arrows, 0 open. Certificate: `DeterminationMap.Trials.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| trial | the whole trial | ClassicalShadows |
| state | hidden eigenstate | ClassicalShadows |
| seed | chosen axis and hidden coin | ClassicalShadows |
| record | observed record | ClassicalShadows |
| axis | axis of the record | ClassicalShadows |
| estimate | per-record estimate for axis 2 | ClassicalShadows |

```mermaid
graph TD
  trial["trial"]
  state["state"]
  seed["seed"]
  record["record"]
  axis["axis"]
  estimate["estimate"]
  trial --> state
  trial --> seed
  trial --> record
  seed --> axis
  record --> axis
  record --> estimate
```

- Equivalence classes: none with more than one node
- Top: trial. Bottom: none (minimal: state, axis, estimate).
- Incomparable pairs of classes: 7. Largest antichain: state, seed, record.
- Longest chain: trial → seed → axis.
- trial is the join of state and seed (`trial_join`). Definitional.

## Cost: Shared versus routed cost

Domain (`List Pair`): All workloads (lists of operand-pair codes) of the toy cost model.

5 arrows, 15 non-arrows, 0 open. Certificate: `DeterminationMap.Cost.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| work | the workload | CostModelSeparation |
| view | set of distinct pairs | CostModelSeparation |
| shared | cost with free sharing | CostModelSeparation |
| len | number of requests | introduced here |
| routed | cost with charged routing | CostModelSeparation |

```mermaid
graph TD
  work["work"]
  view["view"]
  shared["shared"]
  len["len"]
  routed["routed"]
  work --> view
  work --> len
  work --> routed
  view --> shared
```

- Equivalence classes: none with more than one node
- Top: work. Bottom: none (minimal: shared, len, routed).
- Incomparable pairs of classes: 5. Largest antichain: view, len, routed.
- Longest chain: work → view → shared.

## Shadows: gln shadow flags of forests

Domain (`WF10`): Forests reachable from one seed whose allocator is at most 10.

Choices: Window size 10 and the coarse observer are AssumedShadow's choices. 'Coarse' and 'full' shadows are gln shadow flags, not notions of the paper.

17 arrows, 13 non-arrows, 0 open. Certificate: `DeterminationMap.Shadows.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| forest | literal forest | FanForestKnowsAt |
| receipts | receipts at addresses 0..9 | FrontierBUnique |
| live | live set in the window | AssumedShadow |
| full | full shadow (every set visible) | AssumedShadow |
| coarse | coarse shadow (only ⊥ and ⊤ visible) | AssumedShadow |
| leafN | leaf count | FanForestKnowsAt |

```mermaid
graph TD
  forest["forest"]
  receipts["receipts"]
  live["live = full"]
  coarse["coarse = leafN"]
  forest --> receipts
  receipts --> live
  live --> coarse
```

- Equivalence classes: live = full; coarse = leafN
- Top: forest. Bottom: coarse.
- Incomparable pairs of classes: 0. Largest antichain: forest.
- Longest chain: forest → receipts → live → coarse.

## Parse: Parses in the expression sort

Domain (`VE`): All valid expression trees of the wire grammar (one declared start sort, as Theorem 3 requires).

Choices: The rational meaning is AssumedCircuit's ratInterp, which sends escaped tags to 0.

19 arrows, 23 non-arrows, 0 open. Certificate: `DeterminationMap.Parse.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| tree | the parse tree | AssumedCircuit (§08) |
| word | serialized wire word | AssumedCircuit (§08) |
| trajectory | trajectory of that word | Prereg001Other (N07) |
| tag | root tag | AssumedCircuit (§08) |
| arity | arity of the root tag | AssumedCircuit (§08) |
| len | length of the word | introduced here |
| value | rational value | AssumedCircuit (§08) |

```mermaid
graph TD
  tree["tree = word = trajectory"]
  tag["tag"]
  arity["arity"]
  len["len"]
  value["value"]
  tree --> tag
  tree --> len
  tree --> value
  tag --> arity
```

- Equivalence classes: tree = word = trajectory
- Top: tree. Bottom: none (minimal: arity, len, value).
- Incomparable pairs of classes: 5. Largest antichain: tag, len, value.
- Longest chain: tree → tag → arity.

## Donor: Donor plans

Domain (`Plan`): All ordered D/T replication trees (AssumedProduct.Plan).

9 arrows, 11 non-arrows, 0 open. Certificate: `DeterminationMap.Donor.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| plan | the plan | AssumedProduct |
| shape | stored receipt tree of the executed donor | Prereg001Graph (N01) |
| size | number of leaves | AssumedProduct |
| events | number of splits | AssumedProduct |
| short | shortest length for that size | Prereg001Other.shortLen |

```mermaid
graph TD
  plan["plan = shape"]
  size["size"]
  events["events"]
  short["short"]
  plan --> size
  plan --> events
  size --> short
```

- Equivalence classes: plan = shape
- Top: plan. Bottom: none (minimal: events, short).
- Incomparable pairs of classes: 2. Largest antichain: size, events.
- Longest chain: plan → size → short.

## Poly: Expression trees and power sums

Domain (`E`): All binary +/× expression trees over x, y, z.

Choices: The probe family (2^n, 3^n, 5^n) was created in FrontierBUnique.

32 arrows, 40 non-arrows, 0 open. Certificate: `DeterminationMap.Poly.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| tree | the expression tree | FrontierBUnique (§A.6) |
| polyN | polynomial as a multiset of monomials | FrontierBUnique (§A.6) |
| rootsN | multiset of roots | FrontierBUnique (§A.6) |
| psums | gln's power sums ps of the roots | gln GenericPurity.ps |
| probes | all probes | FrontierBUnique (§A.6) |
| probe0 | probe 0 (number of terms) | FrontierBUnique (§A.6) |
| probe1 | probe 1, value at (2,3,5) | FrontierBUnique (§A.6) |
| fix | value at the §A.6 fixture | FrontierBUnique (§A.6) |
| leafN | number of leaves of the tree | FrontierBUnique (§A.6) |

```mermaid
graph TD
  tree["tree"]
  polyN["polyN = rootsN = psums = probes"]
  probe0["probe0"]
  probe1["probe1"]
  fix["fix"]
  leafN["leafN"]
  tree --> polyN
  tree --> leafN
  polyN --> probe0
  polyN --> probe1
  polyN --> fix
```

- Equivalence classes: polyN = rootsN = psums = probes
- Top: tree. Bottom: none (minimal: probe0, probe1, fix, leafN).
- Incomparable pairs of classes: 7. Largest antichain: probe0, probe1, fix, leafN.
- Longest chain: tree → polyN → probe0.

## Spectra: Two-parameter spectra

Domain (`AB`): All ordered pairs (α, β) of complex numbers, read as the two Satake parameters or eigenvalues of a 2×2 matrix.

31 arrows, 25 non-arrows, 0 open. Certificate: `DeterminationMap.Spectra.matrix_sound`.

| node | meaning | origin |
|---|---|---|
| pair | ordered pair (α, β) | FrontierBIncrement |
| spec | unordered spectrum {α, β} | FrontierBIncrement |
| tr | trace α + β | FrontierBIncrement |
| dt | determinant αβ | FrontierBIncrement |
| td | (trace, determinant) | FrontierBIncrement |
| chars | gln's symmetric-power character sequence | gln Symmetric.character |
| totals | sequence of weighted D/T word totals | FrontierBIncrement |
| h2 | character of degree 2 | FrontierBIncrement |

```mermaid
graph TD
  pair["pair"]
  spec["spec = td = chars = totals"]
  tr["tr"]
  dt["dt"]
  h2["h2"]
  pair --> spec
  spec --> tr
  spec --> dt
  spec --> h2
```

- Equivalence classes: spec = td = chars = totals
- Top: pair. Bottom: none (minimal: tr, dt, h2).
- Incomparable pairs of classes: 3. Largest antichain: tr, dt, h2.
- Longest chain: pair → spec → tr.

## Encodings between domains

These are not arrows. Through an encoding e : H → H', an arrow of H' carries back to the encoded nodes on H (`det_restrict`), and a non-arrow between encoded nodes on H carries forward to H' (`not_det_of_restrict`). Nothing else transfers.

| id | from | to | encoding | proved agreement | theorems |
|---|---|---|---|---|---|
| E1 | Route | Wire | routeToWire: each D/T move becomes the same letter | Lossless embedding. Route.counts and Route.gainN agree with Wire.counts and Wire.splitGain. | Encoding.routeToWire_inj, Encoding.route_counts, Encoding.route_gain, Encoding.route_splits |
| E2 | ShortestRouteOnly | Route | Subtype.val (restriction) | Restriction creates the arrow leaf count → counts. | Encoding.restriction_creates_arrow |
| E3 | Route | DTX | routeToDTX | DTX.value agrees with Route.leafN. | Encoding.route_dtx_value |
| E4 | Graph | Wire | graphToWire: bare move kinds | Lossy. The count vector of the bare word gives the allocator. | Encoding.graph_wire_same, Encoding.graph_alloc_of_counts |
| E5 | Graph | Cmp | graphToCmp: leaf counts below ports 0 and 1 | Difference, sign, verdict and port 0 agree. | Encoding.graph_cmp |
| E6a | Records | Cmp | recordsToCmp: the tally as a pair | Difference and total agree. | Encoding.records_cmp |
| E6b | Records | Route | recordsToRoute: one D per hit on each port | Difference of leaf counts equals the tally value. | Encoding.records_route |
| E7 | Trials | (external) six eigenstates | sum of estimates over the six seeds | The summed estimates, and the record law, determine the state; one record does not. | Encoding.trials_sum, Encoding.trials_sum_determines_state, Encoding.law_determines_state |
| E8 | Wire | (external) randomized view channel | ClassicalShadows.viewChan gfyViews | The channel's output law has the same kernel as Wire.views. | Encoding.views_channel |
| E9 | Parse | Wire | Parse.word | Trajectory and length agree. | Encoding.parse_wire |
| E10 | Donor | (external) leaf counts of the routing graph | Plan.size | Donor.short equals ShortestRoute.dist 1 size. | Encoding.donor_short |
| E11a | Route | (external) gln Symmetric.character | gain as degree, parameters (1, -1) | Route.routes equals gln's character 1 (-1) gain. | Encoding.route_character |
| E11b | Spectra | (external) gln complete homogeneous polynomial | spectrum as Satake parameters at a place | Its evaluation equals Spectra.chars. | Encoding.spectra_complete |
| E12 | Cmp | (external) gln sign characters | AssumedProduct.laneChars | Cardinality equals total; gln detSign equals the second lane. | Encoding.lanes_chars |
| E13 | any domain | (external) gln KnowsAt | any finite family e : S → H | Every arrow becomes gln KnowsAt (SeenBy form) on that family. | Encoding.arrow_knowsAt, Encoding.wire_knowsAt |

Freeze, Thirds, Shadows, Cost and Poly have no encoding edge to another mapped domain. Poly contains gln's power sums as one of its own nodes.

## Limits

- The least upper and greatest lower bounds computed inside the chosen node set (`bounds_within_map` in the JSON) depend on which nodes were chosen. Only the joins with a theorem are true joins.
- `InverseBarycentric.lean` is not in gfy-proofs. Its trajectory is used through the mirror in `ShadowsSpace001Coupling.lean`.
- The joint readout of both port counts was left out of the Graph domain.

## Inventory of earlier theorems

Curated list of earlier theorems that establish determination or its failure. 'other_related' lists remaining theorems in the bridges whose statements mention the relation (mostly generic lemmas and conditional placement facts). gfy-proofs outside the bridges was searched by name patterns; the 400-odd dtbr files were not read individually. There are 145 curated entries, and 95 further related statements are in the JSON.

| kind | source | target | domain | theorem | file |
|---|---|---|---|---|---|
| arrow | trajectory | history | wire histories | `invert_trajectory_exact` | gfy-proofs/formal-math/ShadowsSpace001Coupling.lean:104 |
| arrow | trajectory | centroid | wire histories | `dyadic_factors_through_wire` | gfy-proofs/formal-math/ShadowsSpace001Coupling.lean:141 |
| arrow | trajectory | owner | wire histories | `ternary_factors_through_wire` | gfy-proofs/formal-math/ShadowsSpace001Coupling.lean:148 |
| non-arrow | (owner, counts) | history | wire histories | `ternary_and_counts_cannot_recover_wire` | gfy-proofs/formal-math/ShadowsSpace001Coupling.lean:163 |
| non-arrow | owner | history | wire histories | `no_wire_from_ternary` | gfy-proofs/formal-math/ShadowsSpace001Coupling.lean:171 |
| non-arrow | ratio | history | wire histories | `ratio_cannot_recover_wire` | gfy-proofs/formal-math/ShadowsSpace001Coupling.lean:185 |
| non-arrow | ratio | history | wire histories | `no_wire_from_ratio` | gfy-proofs/formal-math/ShadowsSpace001Coupling.lean:195 |
| arrow | trajectory | (centroid, owner) | wire histories | `trajectory_strictly_refines_both` | gfy-proofs/formal-math/ShadowsSpace001Coupling.lean:210 |
| non-arrow | (owner, counts) | centroid | freeze constructions | `same_ternary_and_counts_diff_centroid` | gfy-proofs/formal-math/ShadowsSpace001FreezeOrder.lean:120 |
| non-arrow | owner | centroid | freeze constructions | `no_centroid_from_ternary` | gfy-proofs/formal-math/ShadowsSpace001FreezeOrder.lean:131 |
| non-arrow | ratio | owner | freeze constructions | `same_ratio_diff_ternary` | gfy-proofs/formal-math/ShadowsSpace001FreezeOrder.lean:151 |
| non-arrow | ratio | owner | freeze constructions | `no_ternary_from_ratio` | gfy-proofs/formal-math/ShadowsSpace001FreezeOrder.lean:166 |
| non-arrow | ratio | denominator | thirds depths | `fiber_counterexample_unfinished_thirds` | gfy-proofs/formal-math/ShadowsSpace001Thirds.lean:173 |
| non-arrow | ratio | depth | thirds depths | `no_frame_resolver` | gfy-proofs/formal-math/ShadowsSpace001Thirds.lean:188 |
| non-arrow | ratio | owner | thirds constructions at all depths | `no_ternary_from_ratio_all_depths` | gfy-proofs/formal-math/dtbr_real_gap_v1/cand_bridge_all_depths.lean:136 |
| non-arrow | ratio | depth | thirds depths | `no_depth_from_ratio_all_depths` | gfy-proofs/formal-math/dtbr_real_gap_v2/coupling_bridge_all_depths.lean:178 |
| non-arrow | ratio | owner | thirds constructions at all depths | `freeze_order_all_depths` | gfy-proofs/formal-math/dtbr_real_gap_v3/ShadowsSpace001Unified.lean:127 |
| arrow | trajectory of wireOfDepth | depth | thirds depths | `coupling_separates_all_depths` | gfy-proofs/formal-math/dtbr_real_gap_v3/ShadowsSpace001Unified.lean:225 |
| arrow | trajectory | history | wire histories | `forwardTrajectory_injective` | bridges/ReadoutHistory.lean:257 |
| arrow | trajectory | any readout | wire histories | `readout_factorsThrough_trajectory` | bridges/ReadoutHistory.lean:280 |
| equivalent | trajectory | history | wire histories (entropy form) | `trajectory_entropy_eq_history` | bridges/ReadoutHistory.lean:264 |
| non-arrow | owner / counts / ratio | trajectory | gfy's three witnesses (entropy form) | `witnesses_strict` | bridges/ReadoutHistory.lean:304 |
| non-arrow | centroid | history | wire histories | `centroid_collides` | bridges/ReadoutHistory.lean:312 |
| non-arrow | counts | startsD | wire histories | `countVec_not_decodable` | bridges/ClassicalShadows.lean:442 |
| arrow | trajectory | any real readout | wire histories | `trajectory_decodable` | bridges/ClassicalShadows.lean:450 |
| arrow | record weights | matrix | trace-one 2x2 matrices | `wt_injective` | bridges/ClassicalShadows.lean:346 |
| arrow | record law | Bloch vector | Bloch vectors | `prob_injective` | bridges/ClassicalShadows.lean:350 |
| arrow | record law | eigenstate | six eigenstates | `law_knows_state` | bridges/ClassicalShadows.lean:368 |
| non-arrow | record | state | possible (state, record) pairs | `no_single_record_decoder` | bridges/ClassicalShadows.lean:378 |
| non-arrow | fixed-basis law | other component | Bloch ball | `fixed_not_estimable` | bridges/ClassicalShadows.lean:388 |
| non-arrow | record | state | trials | `observe_not_knows_state` | bridges/ClassicalShadows.lean:555 |
| non-arrow | one randomized view | witness | (witness, view index) | `gfy_view_info_lt` | bridges/ClassicalShadows.lean:584 |
| equivalent | tally value | sum of estimates | record lists | `tally_val` | bridges/ClassicalShadows.lean:629 |
| non-arrow | tally | record list | record lists | `tally_entropy_lt` | bridges/ClassicalShadows.lean:707 |
| arrow | per-address records | guard | forests | `localGuard_eq` | bridges/FanForestKnowsAt.lean:337 |
| arrow | records at v and C | guard | forests | `enabled_congr` | bridges/FanForestKnowsAt.lean:375 |
| arrow | D/T word | leaf count | split histories | `Splits.count_eq` | bridges/FanForestKnowsAt.lean:306 |
| arrow | records at v and C placed at p | guard | placed forest families | `guard_known` | bridges/FanForestKnowsAt.lean:424 |
| arrow | records of all exits | guard | hold families | `guard_known_iff` | bridges/FanForestKnowsAt.lean:453 |
| non-arrow | records at one point | guard | hold families, exits spread out | `no_point_knows_of_spread` | bridges/FanForestKnowsAt.lean:477 |
| non-arrow | count | guard | two-forest fixture | `count_not_knows_guard` | bridges/FanForestKnowsAt.lean:558 |
| non-arrow | count | receipts | two-forest fixture | `count_not_knows_receipts` | bridges/FanForestKnowsAt.lean:563 |
| non-arrow | bare word | forest | two-history fixture | `bare_word_not_knows_state` | bridges/FanForestKnowsAt.lean:568 |
| non-arrow | forest | history | two-history fixture | `state_not_knows_history` | bridges/FanForestKnowsAt.lean:574 |
| arrow | history | guard | finite history families | `history_knows_guard` | bridges/FanForestKnowsAt.lean:580 |
| arrow | trajectory | any readout | finite wire families | `trajectory_knows_readout` | bridges/FanForestKnowsAt.lean:587 |
| non-arrow | counts | history | two-wire fixture | `countVec_not_knows_history` | bridges/FanForestKnowsAt.lean:593 |
| arrow | refusal | guard | forests | `returnRefusal_eq_none_iff` | bridges/FanForestKnowsAt.lean:1162 |
| non-arrow | guard | refusal | two-forest fixture | `guard_not_knows_reason` | bridges/FanForestKnowsAt.lean:1269 |
| arrow | state key | guard | forests | `SameState.enabled_eq` | bridges/FanForestKnowsAt.lean:1297 |
| non-arrow | count | signed | two-forest fixture | `count_not_knows_signed` | bridges/FanForestKnowsAt.lean:1443 |
| non-arrow | port 0 count | signed | two-forest fixture | `one_port_not_knows_signed` | bridges/FanForestKnowsAt.lean:1488 |
| arrow | records at 0..3 | signed | two-forest fixture | `fixture_signed_known` | bridges/FanForestKnowsAt.lean:1494 |
| arrow | (P, Q) | verdict | comparator inputs | `verdict_eq` | bridges/ComparatorModel.lean:784 |
| arrow | records of exit 0 | verdict | finished comparisons | `verdict_known_after` | bridges/ComparatorModel.lean:974 |
| arrow | left-token records | verdict | board families | `verdict_known_of_left` | bridges/ComparatorModel.lean:1087 |
| arrow | either exit record | verdict | quiescent boards | `verdict_known_of_exit` | bridges/ComparatorModel.lean:1128 |
| non-arrow | all slots but one | verdict | loaded boards | `drop_slot_not_known` | bridges/ComparatorModel.lean:1258 |
| non-arrow | one slot | verdict | loaded boards | `spread_slots_not_known` | bridges/ComparatorModel.lean:1263 |
| non-arrow | exit before running | verdict | board fixture | `exit_before_not_known` | bridges/ComparatorModel.lean:1277 |
| non-arrow | source records | verdict | board fixture | `sources_not_known` | bridges/ComparatorModel.lean:1285 |
| non-arrow | P | verdict | bounded inputs | `left_count_not_known` | bridges/ComparatorModel.lean:1292 |
| non-arrow | verdict | P | bounded inputs | `verdict_not_knows_input` | bridges/ComparatorModel.lean:1298 |
| arrow | all slot records | verdict | bounded inputs | `verdict_knowsAt` | bridges/ComparatorModel.lean:1311 |
| arrow | signed | lane verdict | forests | `laneVerdict_iff` | bridges/ComparatorModel.lean:1321 |
| arrow | signed | lane sign | forests | `laneSign_eq` | bridges/ComparatorModel.lean:1329 |
| non-arrow | port 0 count | lane verdict | two-forest fixture | `one_lane_not_known` | bridges/ComparatorModel.lean:1350 |
| arrow | value at one probe | function | propagated functions | `propagated_rigid` | bridges/FrontierMultOne.lean:139 |
| arrow | Satake parameters | object | gln World objects, assuming strong multiplicity one | `smo_full` | bridges/FrontierMultOne.lean:215 |
| arrow | leaves | word | cheapest words when 2cD < cT | `cheapest_rigid` | bridges/FrontierMultOne.lean:222 |
| arrow | leaves | multiset of moves | shortest words | `shortest_rigid_perm` | bridges/FrontierMultOne.lean:240 |
| non-arrow | leaves | word | shortest words | `shortest_not_rigid_eq` | bridges/FrontierMultOne.lean:245 |
| arrow | leaves | word | canonical words | `canonical_rigid` | bridges/FrontierMultOne.lean:249 |
| non-arrow | leaves | multiset of moves | D/T words | `count_not_rigid_perm` | bridges/FrontierMultOne.lean:253 |
| arrow | source | receipt | receipts of one forest | `receipt_rigid` | bridges/FrontierMultOne.lean:257 |
| arrow | trajectory | history | wire histories | `trajectory_rigid` | bridges/FrontierMultOne.lean:271 |
| arrow | records at v and C | guard | forests | `guard_rigid` | bridges/FrontierMultOne.lean:276 |
| non-arrow | cofinite fan data | count | reachable forests | `forests_not_rigid_ae` | bridges/FrontierMultOne.lean:302 |
| non-arrow | records minus one exit | guard | forest and held variant | `guard_not_rigid_drop_one` | bridges/FrontierMultOne.lean:308 |
| non-arrow | trajectory tail | history | wire histories | `trajectory_drop_one` | bridges/FrontierMultOne.lean:316 |
| non-arrow | count | receipt at 0 | reachable forests | `count_not_rigid_forest` | bridges/FrontierMultOne.lean:335 |
| arrow | first k/12+1 coefficients | form | level-one modular forms of weight k | `sturm_rigid` | bridges/FrontierBUnique.lean:61 |
| arrow | window of power sums | multiset | multisets of nonzero roots | `eq_of_ps_window` | bridges/FrontierBUnique.lean:88 |
| arrow | polynomial | value at a point | expression trees | `Expr.eval_eq_poly` | bridges/FrontierBUnique.lean:156 |
| arrow | code | monomial | monomials | `Expr.code_injective` | bridges/FrontierBUnique.lean:210 |
| arrow | roots | polynomial | expression trees | `Expr.roots_inj` | bridges/FrontierBUnique.lean:249 |
| arrow | cofinite probes | polynomial | expression trees | `Expr.poly_rigid_ae` | bridges/FrontierBUnique.lean:254 |
| arrow | 2^m+1 probes | polynomial | trees with ≤ m leaves | `Expr.poly_rigid_window` | bridges/FrontierBUnique.lean:271 |
| arrow | first 2^m+1 probes | polynomial | trees with ≤ m leaves | `Expr.poly_rigid_below` | bridges/FrontierBUnique.lean:284 |
| non-arrow | fixture value | polynomial | trees with ≤ 4 leaves | `Expr.fixture_not_rigid` | bridges/FrontierBUnique.lean:304 |
| non-arrow | probes | tree | expression trees | `Expr.tree_not_rigid` | bridges/FrontierBUnique.lean:309 |
| arrow | receipts | live set | forests from k seeds | `receipts_rigid_live` | bridges/FrontierBUnique.lean:472 |
| arrow | receipts below N | fan data | bounded forests from k seeds | `receipts_rigid_below` | bridges/FrontierBUnique.lean:482 |
| non-arrow | live set | receipt at 1 | forests from one seed | `live_not_rigid_receipts` | bridges/FrontierBUnique.lean:498 |
| non-arrow | receipts | bonds | forests from three seeds | `receipts_not_rigid_bonds` | bridges/FrontierBUnique.lean:504 |
| equivalent | rail A | rail B | finished comparisons | `rails_compl` | bridges/FrontierBUnique.lean:522 |
| arrow | either rail | P ≤ Q | finished comparisons | `rails_rigid_drop_one` | bridges/FrontierBUnique.lean:529 |
| non-arrow | rails | P | finished comparisons | `rails_not_rigid_inputs` | bridges/FrontierBUnique.lean:543 |
| arrow | difference | lanes | canonical lanes | `canonLanes_rigid` | bridges/FrontierBUnique.lean:559 |
| arrow | (sum, difference) | lanes | lanes | `lanes_rigid_sum_diff` | bridges/FrontierBUnique.lean:565 |
| non-arrow | difference | lanes | lanes | `lanes_not_rigid_diff` | bridges/FrontierBUnique.lean:571 |
| arrow | term j ≥ 1 | u | nonnegative rationals | `term_rigid` | bridges/FrontierBUnique.lean:577 |
| non-arrow | term 0 | u | nonnegative rationals | `term_zero_not_rigid` | bridges/FrontierBUnique.lean:589 |
| arrow | full shadow | live slots | forests | `full_shadow_recovers` | bridges/AssumedShadow.lean:135 |
| arrow | full shadow | count | bounded well-formed forests | `full_shadow_mean` | bridges/AssumedShadow.lean:140 |
| equivalent | coarse shadow | count | bounded well-formed forests | `coarse_shadow_iff_count` | bridges/AssumedShadow.lean:145 |
| non-arrow | coarse shadow | full shadow | bounded forests | `fixture_shadows` | bridges/AssumedShadow.lean:153 |
| arrow | word | parse | valid operands | `unique_parse_O` | bridges/AssumedCircuit.lean:184 |
| arrow | word | parse | valid expressions | `unique_parse_E` | bridges/AssumedCircuit.lean:189 |
| non-arrow | word | parse | valid parses of both sorts | `two_sorts` | bridges/AssumedCircuit.lean:202 |
| arrow | gln code | word | short wire words | `short_code_injective` | bridges/AssumedCircuit.lean:294 |
| non-arrow | block value | word | blocks | `same_value_distinct_words` | bridges/AssumedCircuit.lean:342 |
| arrow | occupancy | count | bounded well-formed forests | `occ_count` | bridges/AssumedLadder.lean:48 |
| non-arrow | occupancy | receipt at 0 | forest fixture | `occ_forgets_receipts` | bridges/AssumedLadder.lean:208 |
| non-arrow | occupancy | guard | forest fixture | `occ_forgets_bonds` | bridges/AssumedLadder.lean:211 |
| non-arrow | size | plan | plans | `Plan.subst_not_comm` | bridges/AssumedProduct.lean:76 |
| arrow | (nD, nT) | gain | D/T words | `gain_eq` | bridges/ShortestRoute.lean:117 |
| arrow | (nD, nT) | length | D/T words | `length_eq` | bridges/ShortestRoute.lean:122 |
| equivalent | path from seed | word | D/T words | `all_words_bijection` | bridges/ShortestRoute.lean:267 |
| arrow | greedy word | gain | D/T words | `gain_greedy` | bridges/ShortestRoute.lean:302 |
| non-arrow | multiset of moves | value | D/T/X words | `not_order_independent` | bridges/ShortestRouteBlockers.lean:967 |
| arrow | nD | parity of gain | D/T words | `nD_parity` | bridges/FrontierBIncrement.lean:335 |
| arrow | (nD, nT) | weight | D/T words | `wt_eq` | bridges/FrontierBIncrement.lean:81 |
| non-arrow | closed sum | function | Bool → ℚ | `close_not_injective` | bridges/FrontierBTiling.lean:167 |
| non-arrow | unordered pair | ordered pair | ordered pairs | `m2_eq` | bridges/FrontierTriple.lean:141 |
| arrow | history | owner | wire histories | `wire_knows_ternary` | bridges/PredictedBridges.lean:52 |
| non-arrow | (owner, counts) | centroid | wire histories | `ternary_counts_not_know_centroid` | bridges/PredictedBridges.lean:57 |
| non-arrow | ratio | owner | wire histories | `ratio_not_know_ternary` | bridges/PredictedBridges.lean:64 |
| arrow | word | parse | valid expressions | `parse_known_from_word` | bridges/PredictedBridges.lean:74 |
| arrow | word | parse | valid operands | `operand_parse_known_from_word` | bridges/PredictedBridges.lean:80 |
| arrow | count | distance | naturals | `dist_known_from_count` | bridges/PredictedUntested.lean:36 |
| arrow | gain | distance | D/T words | `shortest_known_from_gain` | bridges/PredictedUntested.lean:42 |
| non-arrow | distance | count | naturals | `count_not_known_from_dist` | bridges/PredictedUntested.lean:58 |
| arrow | trajectory | history | wire histories | `word_known_from_trajectory` | bridges/PredictedUntested.lean:75 |
| arrow | receipt shape | plan | plans | `n01_bridge` | bridges/Prereg001Graph.lean:219 |
| non-arrow | leaf count | plan | plans | `n01_witness` | bridges/Prereg001Graph.lean:215 |
| non-arrow | bare word | state key | legal runs | `n02_analogy` | bridges/Prereg001Graph.lean:259 |
| non-arrow | bare word | state key | runs on menu2 | `n02_not_known_menu2` | bridges/Prereg001Graph.lean:264 |
| arrow | bare word | state key | runs on a one-move menu | `n02_bridge_singleton_menu` | bridges/Prereg001Graph.lean:274 |
| non-arrow | bonds at leaf | chosen split | (forest, leaf, chosen split) | `n10_analogy` | bridges/Prereg001Graph.lean:570 |
| equivalent | trajectory | parse | valid parses in one sort | `n07_bridge_sorted` | bridges/Prereg001Other.lean:237 |
| non-arrow | trajectory | parse | valid parses of both sorts | `n07_analogy_pooled` | bridges/Prereg001Other.lean:271 |
| equivalent | shared cost | number of distinct pairs | workloads | `sharedCost_eq_distinct` | bridges/CostModelSeparation.lean:70 |
| arrow | set of pairs | shared cost | workloads | `shared_known_from_view` | bridges/CostModelSeparation.lean:148 |
| non-arrow | set of pairs | routed cost | workloads | `routed_not_known_from_view` | bridges/CostModelSeparation.lean:155 |
