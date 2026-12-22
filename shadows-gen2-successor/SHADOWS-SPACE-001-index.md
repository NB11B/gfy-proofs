# SHADOWS-SPACE-001 — Master close-out index (Phases 1–4)

The frozen-rule branch is complete as an inventory and as a regime classification. It is open as a derivation. Discharge stays inside the frozen D/T/B/R rules. No D/T/B/R word and no C′ receipt produces any fiber failure recorded in Phases 1–3 and classified in Phase 4. No stage table, retained-receipt map, owner-to-stage index, or new analytic rule has been added. Labels do not discharge seeds. The retained items remain supplied host seeds.

## Phase ledger

| Phase | Record | Status | Summary |
|---|---|---|---|
| Phase 1 | `Work/shadows-gen2-successor/SHADOWS-SPACE-001-phase1-rational.md` | Closed as an inventory. Open as a derivation. | The checklist is in that note: declared seed, signed lanes, denominator guard, shared input on `sqr`, numerator parents under `+`, right-denominator supplier, and source sockets under `×`. Signed lanes, operand order, and the denominator guard are the fibers Phase 4 reads as upstream. None is discharged. |
| Phase 2 | `Work/shadows-gen2-successor/SHADOWS-SPACE-001-phase2-composition.md` | Closed as an inventory. Open as a derivation. | Handoff identity, owner isolation, atomic refusal, and retention after `return_fan` are fiber failures. They block any extension that adds a stage table, a retained-receipt map, or an owner-to-stage index. |
| Phase 3 | `Work/shadows-gen2-successor/SHADOWS-SPACE-001-phase3-analytic.md` | Closed as an inventory. Open as a derivation. | Five analytic items are supplied seeds. The trig-certificate residual vector has eleven components, each with an `H0`/`H1` pointer. |
| Phase 4 | `Work/shadows-gen2-successor/SHADOWS-SPACE-001-phase4-regimes.md` | Closed as a classification. No extension opened. | Three channels over the eleven components, the dependency order, and the six-condition extension gate. All five seeds are retained as host seeds. No seed is an extension candidate. |

## Retained host seeds

| Seed | Place in the order | Verdict in Phase 4 |
|---|---|---|
| Series tail (`exp_tail`, `certify_series`, `verify_series`) | Upstream root | Retained as host seed |
| Alternating arctan remainder (`atan_bound`, `pi_bound`, `verify_pi`) | Upstream root | Retained as host seed |
| Separation from zero (`verify_axis_eml`, `make_log`, `verify_tree`, `real-positive`, `over`) | Upstream root | Retained as host seed |
| Branch bit (`certify_axis_eml`, `y < 0`) | Downstream of the three roots and of the Phase 1 fibers | Retained as host seed |
| Trig certificate (`E1`–`E4`) | Downstream of the three roots and of the Phase 1 fibers | Retained as host seed |

## Locked vector

Read from `SHADOWS-SPACE-001-phase3-analytic.md`. Phase 4 did not change it.

```text
(1/162, 1/18, -2/45, 1/180, 4061/6432, 667717159/1020366720, 4, 17/18, 1303/1206, 289/324, 42436/40401)
```

| Channel | Class | Components |
|---|---|---|
| Hausdorff (6) | Bracket remainder | `E1.sine` (`1/162`), `E1.cosine` (`1/18`) |
| Hausdorff (6) | Sign translation | `E2.order` (`4061/6432`), `E3.sign` (`667717159/1020366720`) |
| Hausdorff (6) | Guard-truncation gap | `E4.cosine` (`17/18`), `E4.cosh` (`1303/1206`) |
| Width, tested − threshold (2) | Tolerance comparison | `E1.width.loose` (`-2/45`, meets `1/10`), `E1.width.strict` (`1/180`, misses `1/20`) |
| Norm, tested − threshold (3) | Zero guard | `E3.norm` (`4`), `E4.norm.cosine` (`289/324`), `E4.norm.cosh` (`42436/40401`), each against `0` |

Width and norm stay off the Hausdorff channel. The full `H0`/`H1` text for each component is in the Phase 3 note.

## Boundary for any later attempt to discharge a seed

The attempt starts outside the frozen D/T/B/R set and meets the Phase 4 gate. The gate text is in `SHADOWS-SPACE-001-phase4-regimes.md`. The six conditions are:

1. Name exactly one root: the series tail, the arctan remainder, or separation from zero.
2. Declare every upstream seed as a named host input.
3. Separate that root's recorded `H0` from `H1` on the retained distinction. A value-only match fails. Width and norm stay off the Hausdorff channel.
4. Leave the Phase 1–4 notes, this index, the five seeds, the eleven pointers, and the locked vector unmodified.
5. Respect the Phase 2 block: no stage table, retained-receipt map, or owner-to-stage index.
6. Mark the rule as an extension outside the frozen set.

No such extension is opened in this index.

## Read-only artifact

This row registers the local wire harness. It does not change the Phase 1–4 notes, the five retained seeds, the eleven `H0`/`H1` pointers, or the locked vector. Those four notes were hashed before the ablation run and matched the same hashes after it.

| Field | Value |
|---|---|
| Script | `Work/shadows-gen2-successor/dtbr_emergence_wires.py` |
| SHA-256 of the script | `68bdb9051bd96072c4c243a92bca74507cb7fad1e046a102743b058286032f77` |
| SHA-256 of the captured stdout | `28776453eacbb16bca811cd1c63321728ac2c1e5a5e836b1e145f76725b751a8` |
| SHA-256 of script bytes followed by stdout bytes | `3fd0e88ee83fce9b5f5d88f522a6d64b8e77409ddb89c08deafec0188fb74d6a` |
| Scope | Demonstrates `DT` fan topology versus `DTBR` bond/return metastructure. Discharges zero Phase 1–4 host seeds. Opens zero extensions. |

The stdout is one run of `python3 dtbr_emergence_wires.py --ablation`, exit code 0: the 49-row audit and the 5-row ablation table. Phase 1–4 SHA-256 values at that run: `5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5`, `8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59`, `ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8`, `608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d`.
