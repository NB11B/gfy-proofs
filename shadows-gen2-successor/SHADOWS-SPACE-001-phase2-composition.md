# SHADOWS-SPACE-001 — Phase 2 diamond replay

Replay of the eight positive diamonds and the negative composition controls on the frozen `Live` rules. Phase 1 is not assumed closed. This note inherits the fiber counterexamples in `SHADOWS-SPACE-001-phase1-rational.md`.

Checked on 2026-12-21 by running `run_diamond_dag_suite` in `Work/shadow_ontology_replay/v2_composition.py`. The producer `Z` is built by `run_scope` on `CountedLive`, which is `Live` plus a move log. The shadows-v3 backend (`Work/shadow-prototype/backend`) has no stage registry, no loan owner, and no handoff check. No C′ receipt was produced.

The three contracts are the host objects `LiveDAG` and `LiveHandle`. `state(w)` stores terminals, fan receipts, and bonds. It does not store a stage name, a loan table, or which subset of owners belongs to a stage.

## Suite

`run_diamond_dag_suite` returned `PASS`.

| Run | Count | Result |
|---|---|---|
| Positive diamonds: build order `XY`/`YX`, unwind order `XY`/`YX`, owner-cycle arity 2/3 | 8 | Each join read `84/216 = 7/18`, then unwound to the saved checkpoint. |
| Aliased loan owner, arities 2 and 3 | 2 | `OwnershipError` before any new move. State and move count unchanged. |
| Early unwind of `Z` while `X` is open, and while `X` and `Y` are open | 2 | `EarlyUnwindError` with 0 moves. The producer handle still verified. |
| Retagged decoy, stripped decoy, and the decoy under its own name | 3 forgeries | `HandoffError`. State unchanged. The decoy reads `2/6`, the same value as `Z`, on disjoint leaves. |
| Foreign loan claim | 1 | `OwnershipError` before any move. |

The function comment says five negative controls. The body has four headings: aliased loan, early unwind, retag/strip, and foreign loan. The retag heading checks three forged handles. All of those refusals ran.

The eight positive runs are a host schedule. `acquire_loan`, `register_stage`, and `unwind_stage` consult `LiveDAG.stages`, `active_owners`, `active_loans`, and `loan_producers`. Those maps are not fan receipts. After a successful unwind, `state(w)` equals the checkpoint taken before the stage. The stage receipts are gone. An unfinished return is not retained in the restored snapshot.

## Handoff identity

Standalone `verify_handoff` compares a handle with `w`: the stage string must equal the expected argument, owners must be non-empty, receipts must equal `w.fans`, leaves must be terminal, and the claimed owners must cover those leaves. It does not consult the registry.

On one `Z` built by `run_scope` (`2` numerator leaves, `6` denominator leaves, `8` moves), renaming that handle to `OTHER` and calling standalone `verify_handoff(w, other, 'OTHER')` succeeds. The registry call `dag.verify_handoff(other, 'OTHER')` raises `HandoffError: stage_id 'OTHER' is not registered as live`. Terminals, fans, bonds, and the move count are the same for both calls.

The pair agrees on every field of `state(w)` and differs on the stage name. The name is the supplied registry key. The disjoint-leaf decoy is a different fact: its leaves are not `Z`'s leaves, so the graph receipts do separate those two packets. That does not put the stage name into the graph.

## Owner isolation

`acquire_loan` refuses an owner that is already in `w.bonds`, `active_owners`, or `active_loans`. The suite's aliased-owner runs are that host check, and they do not move `w`.

`Live.install_bond` is not that check. On the same `Z`, the numerator owner already held one endpoint group. A second `install_bond` of that owner onto a fresh terminal leaf succeeded. The owner then held two groups. The graph records the alias. It does not refuse it.

Which stage owns a loan vertex is `active_owners`, a dict from vertex to string. Two books can name the same bond with two stage strings while `state(w)` stays fixed. The receipt does not determine the consumer.

## Atomic refusal

`return_fan` already refuses one blocked fan. A parent split to two exits, then bonded to another owner, makes `return_fan` return `False` and leaves the snapshot and the move count unchanged.

The stage-sized refusal is not that rule. `_check_unwind_preflight` walks the handle's owner tuple and receipt list before any move. On one bonded fan:

- The handle whose owner is the vertex that holds the bond passes preflight.
- The handle with the same receipt and a different owner vertex fails preflight (`owner … is not releasable`).

The graph is unchanged between those two answers. The refusal depends on the supplied owner list.

The loan table is the same kind of field. With a consumer loan on `Z`, `unwind_stage` raises `EarlyUnwindError: cannot unwind 'Z': active stage loans ((6, 'X'),)` and makes no move. Calling `owner_cycle` on one producer owner, which the graph permits, appends two moves and changes the snapshot. The preflight path and the one-owner path do not agree. Nothing in `state(w)` forces the zero-move schedule.

## What this isolates

| Contract | Suite behavior | In the Live receipt |
|---|---|---|
| Handoff identity | Registry rejects a second name for the same handle. | No. Standalone verification accepts the renamed handle. `state(w)` has no stage string. |
| Owner isolation | `acquire_loan` rejects a reused owner before a move. | No. `install_bond` adds a second group on that owner. The consumer name is not in `state(w)`. |
| Atomic refusal | Preflight and the loan table refuse a whole stage with 0 moves. | Partly for one fan: `return_fan` returns `False` when a bond meets its exits. The whole-stage schedule and the owner subset are supplied. |

None of the three is a D/T/B/R word. The eight diamonds restore only by running the host schedule, and the restored snapshot does not keep the stage receipts.

## A successful `return_fan` deletes its own receipt

Checked on the same `Live.return_fan`. The success path removes `w.fans[parent]` and `w.bonds[parent]`, drops the exits from the terminal set, and puts the parent back. There is no archive. A `FanReceipt` kept in a Python variable is not part of `state(w)`.

| Sequence | `return_fan` | `state(w)` afterward |
|---|---|---|
| Seed `0` only | — | terminal `{0}`, no receipts, no bonds |
| `D(0) → {1, 2}`, then return those exits | `True` | same snapshot as the seed |
| `T(0) → {1, 2, 3}`, then return those exits | `True` | same snapshot as the seed |
| Inner `D(1) → {3, 4}` under `D(0) → {1, 2}`, return the inner fan | `True` | terminal `{1, 2}`, receipt `(0, {1, 2})` remains |
| Then return the outer fan | `True` | same snapshot as the seed |
| `D(0)` returned while a second fan `(1, {5, 6})` is bonded to owner `2` | `True` | the second fan and that bond remain; parent `0` does not |
| Fan bonded to another owner | `False` | snapshot unchanged, because the return did not run |
| `owner_cycle` on an owner bonded to `{0}` | the inner `return_fan` is `True` | owner is terminal again and holds no bond. The detached receipt `(1, {2, 3})` is not in `state(w)` |

The binary receipt and the ternary receipt differ, and both differ from the world that never split. After the return, all three snapshots are `terminal {0}`, empty receipts, empty bonds. Every post-return field agrees. The receipt the handoff contract needs is the one that was deleted: checking `w.fans` for parent `0` raises a mismatch, `None` against `FanReceipt(parent=0, exits={1, 2})`.

An unrelated fan can sit through someone else's return. That is the deletion being local to the parent argument. It is not the returned receipt surviving. A refused return also leaves the receipt in place, and it does so by not returning.

No successful `return_fan` keeps its own fan, its own parent bond, or the exits in `state(w)`. Unfinished returns are not retained memory under the current rule.

## No Live table keeps a stage receipt after the return

`Live` has four fields: `names`, `terminal`, `fans`, and `bonds`. `state(w)` reads the last three. `CountedLive` adds `moves`, a list of letters. `return_fan` appends `'R'` on success and still deletes the fan and the parent bond. Nothing in either class is a stage archive.

A stage-shaped return and an ordinary return are the same call. Both are `D(0) → {1, 2}` and then `return_fan`. Afterward:

| Carrier | `state(w)` | `moves` |
|---|---|---|
| Seed only | terminal `{0}`, empty receipts, empty bonds | absent |
| Stage return | the same snapshot | `['D', 'R']` |
| Ordinary return | the same snapshot | `['D', 'R']` |

The snapshot collapses the stage receipt with the empty case. The letter log separates "a double and a return happened" from the bare seed, and it does not separate the stage from the ordinary return. It does not store the parent, the exits, the owners, or a stage name. Two binary returns whose exits were `{1, 2}` and `{2, 3}` both leave `moves == ['D', 'R']`. The log agrees. The receipt bodies do not.

`LiveDAG.stages` can still hold a handle after `return_fan`, because the return does not write that dict. The handle's receipt is then stale: `verify_handoff` raises `receipt mismatch at parent 0: None != FanReceipt(parent=0, exits={1, 2})`. A table the return does not update, and which no longer matches `w`, is not a place the contracts can query.

There is no construction, inside the tables these rules already update, that keeps a stage receipt queryable after `return_fan` succeeds while ordinary returns still delete theirs. The two returns are one path. The post-return snapshot has no field in which the stage receipt is present and the empty case is absent.

Phase 1 counterexamples stay on record. Retention of a stage receipt is a supplied mechanism relative to the current `Live` rules. Handoff, owner isolation, and atomic refusal have no Live location once the return has run.

## Phase 2 inventory close

The continuation chosen here does not add a stage table, a retained-receipt map, or an owner-to-stage index. Those would be new rules. Phase 2 closes as an inventory, in the same sense as Phase 1: every named contract has a recorded fiber, and none is discharged.

| Contract | Result under the frozen rules |
|---|---|
| Handoff identity | The stage name is a registry string. `state(w)` does not store it. A renamed handle passes standalone verification. |
| Owner isolation | `install_bond` accepts a second group on the same owner. The consumer name is not in the snapshot. |
| Atomic refusal | One blocked fan returns `False` with no move. The whole-stage schedule depends on the supplied owner list. |
| Retention after `return_fan` | The returned receipt is deleted. The post-return snapshot matches a bare seed. No table the success path updates still holds the stage receipt. |

Phase 2 is not a derivation. Phase 3 starts from the frozen analytic carriers and carries these fibers forward. The extension ticket is not opened.
