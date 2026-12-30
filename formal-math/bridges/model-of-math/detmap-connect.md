# Connecting the determination map

This looks for proved encodings between the isolated domains of `determination-map.md`. The root assumption "all of math is connected" is the hypothesis being checked and is not used as evidence. The theorems are in `DetMapConnect.lean` (namespace `DetMapConnect`), with no `sorry` and only the axioms propext, Classical.choice and Quot.sound.

## Result

| edges counted | components | outside the main component |
|---|---|---|
| Before: earlier encodings between two mapped domains | 9 | Freeze, Thirds, Trials, Cost, Shadows, Donor, Poly, Spectra |
| Before, also reading E7, E10 and E11 as links | 6 | Freeze, Thirds, Cost, Shadows, Poly |
| After: counted total encodings C1–C6 | 3 | Cost, Spectra |
| After: plus restricted encodings R1–R4 | 2 | Cost |
| After: C1–C6 plus indexed relations I1–I2 | 2 | Cost |
| After: everything, including weak candidates W1–W3 | 1 | none |
| Sensitivity: C and R without C5 | 2 | Cost |

The earlier map named five isolated domains. Eight have no encoding into another mapped domain, because Trials (E7), Donor (E10) and Spectra (E11) were linked only to external objects. The earlier edges are taken as given.

On this map 14 of 16 domains are in one component under the strictest count, and 15 of 16 when restricted encodings count. Cost stays separate unless a generic candidate is accepted. This concerns 16 chosen domains, not mathematics in general.

## Criterion

A correspondence between node A of the source and node B of the target is faithful when B ∘ e and A have the same kernel (`Corr`). Then an arrow of the target pulls back to the source (`pull`) and a non-arrow of the source pushes forward to the target (`push`).

- **Formal gate** (`Gate`): a faithful correspondence of a non-constant node. Constant maps fail it (`const_fails_gate`).
- **Why that is not enough.** A loose correspondence exists between any two varying nodes (`loose_criterion_vacuous`). Any countable domain injects into any infinite one (`injection_cheap`). Even exact agreement can be manufactured by choosing e (`gate_by_choice`, `cost_route_artificial`).
- **Grounding.** An edge therefore counts only if e is also fixed by what the objects mean: an execution, a serialization, an evaluation, or a construction whose image provably realizes their defining content. This part is Grok Bot's judgment, stated for each edge.

Tiers: **C** counted and total; **R** counted but defined on a subdomain; **W** proved but weak or conflicting, not counted; **I** indexed relation through one fixed spectrum.

## Counted total encodings

### C1. Donor → Route

The splits of a plan in preorder (binary node = D, ternary = T). Map: `donorToRoute`.

- Grounding: Executing the plan is a split history with exactly this word (build_splits).
- Injective: no (`donorToRoute_not_inj`)
- Correspondences: events ↔ len (equal); size ↔ leafN (equal); short ↔ distN (equal)
- Transfers: Donor.events ↛ Donor.size gives Route.len ↛ Route.leafN; Donor.events ↛ Donor.short gives Route.len ↛ Route.distN; Donor.size ↛ Donor.events gives Route.leafN ↛ Route.len; Route.leafN → Route.distN gives Donor.size → Donor.short; Donor.short ↛ Donor.events gives Route.distN ↛ Route.len; Donor.short ↛ Donor.size gives Route.distN ↛ Route.leafN
- Theorems: `build_splits`, `donor_route_len`, `donor_route_leaves`, `donor_route_dist`, `donor_route_corr`, `donor_route_gate`, `donor_route_transfer`
- Note: Makes E10 a direct edge between mapped domains.

### C2. Freeze → Donor

The nesting trees named in gfy: B(B(a,b),c), B(a,B(b,c)) twice, and one T split. Map: `freezeToDonor`.

- Grounding: gfy documents the trees, and conOfPlan recomputes all four records from them.
- Injective: no (`freezeToDonor_not_inj`)
- Correspondences: whole ↔ plan (conOfPlan recomputes the record); counts ↔ events (d + t)
- Transfers: Donor.plan → Donor.events gives Freeze.whole → Freeze.counts; Freeze.counts ↛ Freeze.whole gives Donor.events ↛ Donor.plan
- Theorems: `freeze_donor_record`, `freeze_donor_events`, `freeze_donor_corr`, `freeze_donor_gate`, `freeze_donor_size_const`, `freeze_donor_transfer`
- Note: Injective on records; cRightNest and cUnfinishedD1 are the same record. Grouping a T split as (2,1,0) is read off gfy's single example. Donor.size is 3 on the whole image.

### C3. Thirds → Donor

The finite unfolding of gfy's x = B(a, B(x, b)). Map: `thirdsToDonor`.

- Grounding: The dyadic leaf weights of the unfolded plan equal gfy's state and denominator at every depth.
- Injective: yes (`thirdsToDonor_inj`)
- Correspondences: depth ↔ events (events = 2n); den ↔ size (size = 2n+1 where den = 4^n)
- Transfers: none
- Not transferred (created by restriction): Thirds.depth → Thirds.den holds although Donor.events ↛ Donor.size; Thirds.den → Thirds.depth holds although Donor.size ↛ Donor.events
- Theorems: `thirds_donor_events`, `thirds_donor_size`, `thirds_donor_state`, `thirds_donor_freeze`, `thirds_donor_corr`, `thirds_donor_gate`, `thirds_donor_restriction`
- Note: The matched mapped nodes are only scalings of n; the substance is the auxiliary state theorem. No informative transfer is possible, because the informative Thirds nodes are all equivalent.

### C4. Shadows → Donor

The plan stored in the receipts below the seed. Map: `shadowsToDonor`.

- Grounding: Reads the tree the forest stores, and undoes R2.
- Injective: no (`shadowsToDonor_not_inj`)
- Correspondences: leafN ↔ size (equal); coarse ↔ size (same kernel)
- Transfers: Donor.size → Donor.size gives Shadows.leafN → Shadows.coarse; Donor.size → Donor.size gives Shadows.coarse → Shadows.leafN
- Theorems: `shadows_donor_size`, `shadows_donor_corr`, `shadows_donor_gate`, `shadows_donor_of_receipts`, `shadows_donor_retract`
- Note: Forgets the allocator, bonds and addresses. Only one class corresponds, so no arrow or non-arrow transfers.

### C5. Donor → Poly

Each leaf is the term x and each split is a sum. Map: `donorToPoly`.

- Grounding: Substituting plans multiplies term counts exactly as × does (donor_poly_subst), the product law of §03.
- Injective: no (`donorToPoly_not_inj`)
- Correspondences: size ↔ leafN (equal); size ↔ probe0 (cast ℕ → ℚ)
- Transfers: none
- Not transferred (created by restriction): Donor.size → Donor.size holds although Poly.leafN ↛ Poly.probe0; Donor.size → Donor.size holds although Poly.probe0 ↛ Poly.leafN
- Theorems: `donor_poly_leaves`, `donor_poly_probe0`, `donor_poly_subst`, `donor_poly_corr`, `donor_poly_gate`
- Note: The weakest counted edge: the choice of x is arbitrary and only the count class corresponds. Without it Poly is still attached through R3.

### C6. Trials → Records

The observed record as a one-element record list. Map: `trialsToRecords`.

- Grounding: Same object type and same estimator.
- Injective: no (`trialsToRecords_not_inj`)
- Correspondences: record ↔ recs ([r]); estimate ↔ estSum (equal)
- Transfers: Records.recs → Records.estSum gives Trials.record → Trials.estimate; Trials.estimate ↛ Trials.record gives Records.estSum ↛ Records.recs
- Theorems: `trials_records_est`, `trials_records_corr`, `trials_records_gate`, `trials_records_transfer`
- Note: Makes the E7 link a direct edge.

## Restricted encodings

On a subdomain, arrows from either side hold there, and a non-arrow seen there holds on the full domain. An arrow of the source does not carry over to the full target.

### R1. Route → Shadows

The chain forest itself. Map: `routeToShadows`.

- Scope: D/T words whose chain forest has allocator ≤ 10.
- Grounding: Identity on the forest.
- Injective: yes (`routeToShadows_inj`)
- Correspondences: chainForest ↔ forest (equal); word ↔ forest (injective); leafN ↔ leafN (equal); leafN ↔ coarse (same kernel)
- Transfers: Shadows.forest → Shadows.forest gives Route.chainForest → Route.word (on subdomain); Shadows.forest → Shadows.leafN gives Route.chainForest → Route.leafN (on subdomain); Route.chainForest → Route.leafN gives Shadows.forest → Shadows.leafN (on image); Shadows.forest → Shadows.coarse gives Route.chainForest → Route.leafN (on subdomain); Route.chainForest → Route.leafN gives Shadows.forest → Shadows.coarse (on image); Shadows.forest → Shadows.forest gives Route.word → Route.chainForest (on subdomain); Shadows.forest → Shadows.leafN gives Route.word → Route.leafN (on subdomain); Route.word → Route.leafN gives Shadows.forest → Shadows.leafN (on image); Shadows.forest → Shadows.coarse gives Route.word → Route.leafN (on subdomain); Route.word → Route.leafN gives Shadows.forest → Shadows.coarse (on image); Route.leafN → Route.leafN gives Shadows.leafN → Shadows.coarse (on image); Route.leafN → Route.leafN gives Shadows.coarse → Shadows.leafN (on image); Shadows.coarse ↛ Shadows.forest, from [T] and [D,D]
- Theorems: `route_shadows_corr`, `route_shadows_gate`, `route_shadows_transfer`, `route_shadows_roundtrip`

### R2. Donor → Shadows

The executed donor forest itself. Map: `donorToShadows`.

- Scope: plans whose donor forest has allocator ≤ 10.
- Grounding: Identity on the forest.
- Injective: yes (`donorToShadows_inj`)
- Correspondences: shape ↔ forest (shapeOf f 0); size ↔ leafN (equal)
- Transfers: Shadows.forest → Shadows.leafN gives Donor.shape → Donor.size (on subdomain); Donor.shape → Donor.size gives Shadows.forest → Shadows.leafN (on image); Shadows.leafN ↛ Shadows.forest, from the two six-leaf products of §03
- Theorems: `donor_count`, `donor_shadows_corr`, `donor_shadows_gate`, `donor_shadows_transfer`, `shadows_donor_retract`

### R3. Poly → Parse

Bind x, y, z to 1/3, 1/2, 2; + is tag D and × is tag B. Map: `polyToParse`.

- Scope: compound expressions (a bare variable is an operand, outside the expression sort).
- Grounding: Reproduces the paper's words W17, W18 and W19 exactly.
- Injective: yes (`polyToParse_inj`)
- Correspondences: fix ↔ value (equal); tree ↔ tree (injective)
- Transfers: Parse.tree → Parse.value gives Poly.tree → Poly.fix (on subdomain); Poly.tree → Poly.fix gives Parse.tree → Parse.value (on image); Parse.value ↛ Parse.tree, from (x+y)z and xz+yz
- Theorems: `poly_parse_value`, `poly_parse_paper`, `poly_parse_corr`, `poly_parse_gate`, `poly_parse_transfer`

### R4. Poly → Spectra

The two roots as the two eigenvalues. Map: `polyToSpectra`.

- Scope: expressions with exactly two roots.
- Grounding: Roots and spectrum are the same multiset, and psOfChars computes the power sums from the character sequence.
- Injective: no (`polyToSpectra_not_inj`)
- Correspondences: rootsN ↔ spec (cast ℚ → ℂ); probe1 ↔ tr (cast ℚ → ℂ); psums ↔ chars (psOfChars (chars) = psums)
- Transfers: Spectra.spec → Spectra.tr gives Poly.rootsN → Poly.probe1 (on subdomain); Poly.rootsN → Poly.probe1 gives Spectra.spec → Spectra.tr (on image); Spectra.spec → Spectra.chars gives Poly.rootsN → Poly.psums (on subdomain); Poly.rootsN → Poly.psums gives Spectra.spec → Spectra.chars (on image); Spectra.chars → Spectra.spec gives Poly.psums → Poly.rootsN (on subdomain); Poly.psums → Poly.rootsN gives Spectra.chars → Spectra.spec (on image); Spectra.chars → Spectra.tr gives Poly.psums → Poly.probe1 (on subdomain); Poly.psums → Poly.probe1 gives Spectra.chars → Spectra.tr (on image)
- Theorems: `poly_spectra_spec`, `poly_spectra_tr`, `psOfChars_eq`, `poly_spectra_psums`, `poly_spectra_corr`, `poly_spectra_gate`, `poly_spectra_transfer`

## Weak candidates (not counted)

### W1. Freeze → Wire

[D,B], [B,D], [B,D], [T], following the comments in gfy's coupling file. Map: `freezeToWire`.

- Grounding: Documented in gfy, but it rests on the lookup tables and contradicts gfy's own counts.
- Injective: no
- Correspondences: centroid ↔ centroid (equal); owner ↔ owner (equal); ratio ↔ ratio (equal)
- Transfers: Wire.centroid → Wire.owner gives Freeze.centroid → Freeze.owner; Wire.centroid → Wire.ratio gives Freeze.centroid → Freeze.ratio; Freeze.owner ↛ Freeze.centroid gives Wire.owner ↛ Wire.centroid; Freeze.owner ↛ Freeze.ratio gives Wire.owner ↛ Wire.ratio; Freeze.ratio ↛ Freeze.centroid gives Wire.ratio ↛ Wire.centroid; Freeze.ratio ↛ Freeze.owner gives Wire.ratio ↛ Wire.owner
- Theorems: `freeze_wire_agree`, `freeze_wire_corr`, `freeze_wire_gate`, `freeze_wire_transfer`, `freeze_wire_counts_conflict`

### W2. Thirds → DTX

2n doubling moves. Map: `thirdsToDTX`.

- Grounding: Only the number 4^n is shared; the recurrence for b cannot start at 1.
- Injective: yes (`thirdsToDTX_inj`)
- Correspondences: den ↔ value (equal)
- Transfers: none
- Theorems: `thirds_dtx_value`, `thirds_dtx_corr`, `thirds_dtx_gate`, `thirds_step_from_zero`

### W3. Wire → Cost

Each letter coded as a request. Map: `wireToCost`.

- Grounding: Generic list structure; nothing in the sources links the two.
- Injective: yes (`wireToCost_inj`)
- Correspondences: len ↔ len (cast)
- Transfers: none
- Theorems: `wire_cost_len`, `wire_cost_corr`, `wire_cost_gate`, `wire_cost_hasD`
- Note: The distinct view also determines hasD, in one direction only.

## Derived composites

- Freeze → Route (C2 then C1), `freezeToRoute`: counts = counts. `freeze_route_counts`, `freeze_route_corr`, `freeze_route_gate`, `freezeToRoute_not_inj`
- Shadows → Route (C4 then C1), `shadowsToRoute`: leafN = leafN; coarse and chainLeaves share a kernel. `shadows_route_leaves`, `shadows_route_corr`, `shadows_route_gate`, `shadowsToRoute_not_inj`, `shadows_route_lossy`

## Indexed relations

These tie a whole sequence to one point of Spectra. They are not maps between domains.

- I1. Route and Spectra: For one fixed spectrum with (trace, determinant) = (1, −1), chars (gain w) = routes w. (`route_spectra_indexed`)
- I2. Thirds and Spectra: For the fixed spectrum {4, 1}, chars n = b(n+1) and 2·chars n = a(n+1). (`thirds_spectra_indexed`)

## Obstructions

- `freeze_route_obstruction`: No map Freeze → Route keeps the counts exactly and the centroid faithfully on the word.
- `freeze_wire_obstruction`: No wire history has both the centroid and the counts of cLeftNest.
- `thirds_dtx_obstruction`: No map Thirds → DTX has value = b, since DTX starts at 1.
- `thirds_freeze_obstruction`: No map Thirds → Freeze carries depth faithfully.
- `route_shadows_total_obstruction`: No total map Route → Shadows keeps the chain forest.
- `route_shadows_count_obstruction`: No total map Route → Shadows keeps the leaf count.
- `shadows_graph_disjoint`: No Shadows forest (one seed) equals a Graph forest (two seeds).
- `poly_spectra_total_obstruction`: No total map Poly → Spectra carries the roots onto the spectrum.
- `poly_spectra_ps_obstruction`: No total map Poly → Spectra carries the power sums through psOfChars.
- `spectra_no_injection`: Spectra is uncountable and injects into no countable domain.
- `cost_shared_bounded`: On any letterwise image of wires the shared cost is at most 4.
- `cost_no_unbounded`: So under a letterwise map no unbounded Wire node corresponds faithfully to the shared cost.
- `cost_wire_letterwise`: Any letterwise map of requests into four letters loses the shared cost.
- `cost_route_obstruction`: No map Cost → Route carries view and routed cost faithfully onto counts and length.

## Status by domain

- **Freeze**: connected (C2)
- **Thirds**: connected (C3)
- **Shadows**: connected (C4, R1, R2)
- **Poly**: connected (C5, R3)
- **Cost**: not found. Only a generic letterwise candidate (W3) exists, with obstructions for letterwise maps.
- **Donor**: connected (C1). Isolated before under the strict reading.
- **Trials**: connected (C6). Isolated before under the strict reading.
- **Spectra**: connected only on a subdomain (R4) and through indexed relations (I1, I2). No total pointwise encoding found.

## Limits

- "Not found" means this search found nothing that meets the criterion. The obstructions rule out specific forms only.
- Lean cannot check the grounding condition. The table shows how the count moves with the choice of tier.
- Components are undirected. Sharing a component does not mean information flows between any two of its domains.
- The transfer lists are read off the certified matrices. The `*_transfer` theorems check examples in Lean.
