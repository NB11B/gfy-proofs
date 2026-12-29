> Working note by Grok Bot. "I", "my" and "mine" refer to Grok Bot. File paths refer to the original working directory; in this package the per-file compile scripts print to stdout and recorded Python output is in `results/`.

# Two-rail comparator on the live-graph model

Source: Nathanael J. Bocker, "An Ontology of Math from First Principles", rev. 04, mainly §10, with §01, §02, §04, §05, §09, §A.3 and §B.

Files in `/workspace/research/bridges/`: `ComparatorModel.lean` (namespace `ComparatorModel`, imports `FanForestKnowsAt` unchanged), `compile_comparator.sh`, `ComparatorModel.log`, `comparator_check.py`, `comparator_check.out`. Compiled oleans are in `oleans_comparator/`.

## Model

The comparator decides P ≤ Q for nonnegative integers P and Q. Rail A carries (P, Q) and rail B carries (Q+1, P). Each left token owns a hold on its rail's exit. A matched right token owns a hold on its left mate, and an unmatched left token carries an unowned hold. Returning a right token frees its mate, and returning that mate removes one hold on the exit. The run and the guards use only the live graph's Return guard and `step`. The comparator is loaded from seeds by legal D and B moves (`load_legal`).

## Main theorems

Correctness, for all P and Q:
- `maximal_correct`: after every maximal run of token returns, in any order, the first exit is enabled iff P ≤ Q and the second iff Q+1 ≤ P.
- `maximal_exclusive`: exactly one exit is enabled.
- `maximal_confluent`: all maximal runs end in the same state.
- `reachable_sound`, `reachable_never_both`: at every intermediate state an open exit is already correct, and the two exits are never open together.
- `reachable_extends`: every reachable state can be finished.
- `verdict_iff`, `runCmp_exitB`, `sweep_orders_agree`: the executable run agrees with this.
- `dispatch_spec`: attempting both exit returns restores exactly the expected exit.
- `delete_bonds_opens_both`: deleting only the comparison bonds opens both exits.
- `Placed.left_open`, `Placed.exit_open`, `release_step`: a left token's guard reads its local hold, and the exit's guard reads whether any left token survives.

Locality and knowledge (gln's `KnowsAt`, through `Seen`):
- `cell_guard_known`, `pin_known_of_fixed`: a cell's guard is known from its fan's records. Across states of one loaded comparator, the record of its held child is enough.
- `forecast_eq_verdict`, `verdict_known_of_left`: at any stage, before, during or after the run, a point holding the held-child record of every left slot of rail A knows the verdict.
- `verdict_known_of_exit`, `verdict_known_after`: after the run, the records of one exit are enough. On the fixed board, the held child of either exit suffices.
- `verdict_known_iff`: over all inputs P, Q ≤ M, observing the held children of rail A's M left slots at load time, a point knows the verdict iff all M records sit there.
- `drop_slot_not_known`, `spread_slots_not_known`: dropping any one slot, or spreading the slots over distinct points, loses the verdict. The witness for slot i is (i+1, i+1) against (i+1, i).
- `exit_before_not_known`: before the run, the whole first exit fan does not know the verdict ((1,1) against (1,0)).
- `sources_not_known`, `left_count_not_known`: all source records without children, or P alone, are not enough. `verdict_not_knows_input`: the verdict does not recover P.
- `verdictTensor_img`: a tensor holding only the verdict is a local image, in gln's sense, of the slot records.

Signed lanes (my extension):
- `laneVerdict_iff`, `laneSign_eq`: loading (|P|, |N|) decides whether |P|−|N| ≤ 0, and a second comparator with the lanes swapped gives the three-way sign. `fixture_laneSign` checks k = −6.
- `laneVerdict_known`, `one_lane_not_known`: the records used by `signed_known` also determine this verdict, and one lane's count does not.

Certified bounds:
- `crossVerdict_iff`, `ratVerdict_iff`: loading P = a·d, Q = b·c decides a/b ≤ c/d.
- `exp_enclosure`, `e_enclosure`: 0 ≤ e^u − S_n ≤ W_n for rational 0 ≤ u ≤ 1, with W_n = t_{n+1}/(1 − u/(n+2)).
- `exists_stop`, `continue_before_stop`, `emit_certified`: for every positive tolerance the loop stops, the second exit opens at each earlier degree, and the emitted interval [S_n, S_n+W_n] contains e with width at most the tolerance.
- `fixture_degree_two` and the three `fixture_stop_*` theorems confirm the paper's values: 1/4 stops at degree 2 (2/9, 8 ≤ 9), 2/9 at degree 2 (18 = 18), 1/16 at degree 3 (5/96, 80 ≤ 96).
- `ceil_encoding_iff`, `rounded_box_wider`: the §A.3 caveat. A test passed on the incoming width does not bound the width of an outwardly rounded box such as [79/16, 81/16].

## Axioms

`ComparatorModel.lean` compiles on Lean 4.34.1 with Mathlib d13f23b, exit code 0, with no `sorry`. `#print axioms` was run on all 117 theorems: 98 use [propext, Classical.choice, Quot.sound], 16 use [propext, Quot.sound], 2 use [propext], and 1 uses none. No other axioms occur.

## Python checks

`comparator_check.py` reuses the set-based model of `fanforest_check.py`. It ran 24,219 checks with 0 mismatches.
- Sweeps in forward, reverse and random order for P, Q ≤ 8 (324), a 7×7 grid in two orders (98), and ternary cells (25).
- All 1,395 reachable states for P, Q ≤ 3: soundness, forecast and bond deletion (1,395 each), maximal states and confluence (32), local against global guards (18,827).
- Dispatch (36) and board agreement (90).
- Knowledge: sufficiency (25), exact characterization (62), dropped slots (15), counterexamples (20).
- Signed lanes (200), cross-products (144), exp enclosures (52), degree-two values (5), the three stopping rows run on the live graph (3), §A.3 (76).
- Control: without the extra token, both exits open on 5 of 5 ties, as expected.

## Modeling choices (mine, not the paper's)

1. Each token and each exit is a supplied seed opened by one D, and a hold touches the first child of that fan. The numbering of cells is mine.
2. The zipper pairs the i-th left token with the i-th right token.
3. Unmatched right tokens get a fan and no bonds, so they return freely.
4. The maximal run closes tokens only. The exits are probed afterward, and a separate dispatch step returns the open exit.
5. "The comparison bonds" means every bond the loader installed.
6. Per-address records and their placement in the plane come from `FanForestKnowsAt`. The fixed-capacity board, where unused slots are opened without holds, is mine. The exact iff holds for that family and those observed records only.
7. Applying the comparator to signed lanes is my extension.
8. The loop loads reduced fractions and starts at degree 0.
9. For §A.3 I read the test as min(cap, ⌈w/ε⌉) ≤ 1 with cap ≥ 2, and the incoming interval [159/32, 161/32] is illustrative.

## Ambiguities and limits

- The paper cites `shadow_control_ledger.md` [5] for this construction. It is linked only from a private library and is not in the available files, so details it may settle were filled in as above.
- "Unmatched left tokens have an unowned hold" does not say where the hold sits. I read it as an unowned hold on that left token, which is what "A left token's Return guard reads its local hold" requires.
- The shape of a token, the fate of unmatched right tokens, the pairing rule, and whether the maximal run includes the exits are unspecified.
- The paper does not say whether raw or reduced fractions are loaded. The three table rows match reduced fractions. It also does not give the loop's starting degree.
- The 49 comparison pairs are not listed. My 7×7 grid only matches their number.
- §A.3 gives neither the cap nor the threshold of the capped encoding.
- Not modelled: the raw packet forms and event counts of §09, range reduction, and the log and arctangent kernels. The analytic bound, the tolerance and the feedback remain supplied, as the paper says.
- The Lean fixtures for the three table rows go through the general correctness theorem. Direct kernel evaluation covers only small inputs, while Python runs all three rows on the live graph.
