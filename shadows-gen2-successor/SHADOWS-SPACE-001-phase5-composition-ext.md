# SHADOWS-SPACE-001 — Phase 5 Standalone Protocol Extension (Option A)

> **Extension tag:** `EXT-PHASE5-COMPOSITION-OUTSIDE-DTBR-AND-PHASE4-GATE`
> **Companion script:** `Work/shadows-gen2-successor/ext_composition_test.py`
> **Script SHA-256:** `430a2fd5dc2ccdbe08258e56c6d18e74183477c91c67733bfa02b59bdc558e9e`
> **Run status:** `python3 ext_composition_test.py` — exit code `0` (`10/10` checks passed)

This note specifies and logs a standalone protocol wrapper (`ProtocolWorld`) layered **outside** both the frozen `D/T/B/R` rule set and the Phase 4 six-condition extension gate (which explicitly blocks adding a stage table, retained-receipt map, or owner-to-stage index inside the frozen grammar). It leaves `SHADOWS-SPACE-001-index.md`, Phases 1–4, and both Option B artifacts strictly read-only.

## 1. Added Protocol Structures (Outside Frozen Rules)

- **Issued-handle / stage table (`issued_handles`):** Maps `stage_id -> StageHandle(stage_id, token, owners, roots, receipts)` using a per-issue `secrets.token_hex(16)` nonce.
- **Owner-to-stage & loan-count index (`owner_stage`, `loan_counts`):** Assigns distinct ownership per vertex and explicit reference-counted consumer holds (`producer_stage -> {consumer_stage: count}`).
- **Retained-receipt archive (`retained_receipts`):** Records stage-tagged `RetainedFan(stage_id, parent, exits, op="R")` entries when `return_fan` succeeds, while ordinary untagged returns leave the archive empty and frozen `state(w)` still deletes the returned fan as documented in Phase 2.

## 2. Acceptance Test Results (Read-Only Against `v2_composition.CountedLive`)

| Test Case | Expected | Observed | Result |
| --- | --- | --- | --- |
| `Handoff identity (genuine Z)` | `PASS` | `accepted=True` | PASS |
| `Handoff identity (retagged 2/6 decoy + renamed)` | `REJECT both; state unchanged` | `decoy=ProtocolHandoffError; renamed=ProtocolHandoffError` | PASS |
| `Handoff identity (empty owners/roots/receipts)` | `REJECT all 3; state unchanged` | `eo=True, er=True, ec=True` | PASS |
| `Owner isolation (alias & foreign claim)` | `REJECT both; 0 moves` | `alias=ProtocolOwnershipError; foreign=ProtocolOwnershipError` | PASS |
| `Owner isolation (close X preserves Y)` | `Y hold intact (count=1)` | `y_intact=True; loans={'Y': 1}` | PASS |
| `Atomic refusal (1 outstanding hold: X)` | `REJECT EarlyUnwindError; 0 moves; state+log unchanged` | `ProtocolEarlyUnwindError; unchanged=True` | PASS |
| `Atomic refusal (2 outstanding holds: X, Y)` | `REJECT EarlyUnwindError; 0 moves; state+log unchanged` | `ProtocolEarlyUnwindError; unchanged=True` | PASS |
| `Atomic refusal (clean unwind after both released)` | `PASS; stage handle retired` | `ok=True; retained_count=6` | PASS |
| `Retention after return_fan (live external ref preserved)` | `frozen drops parent 0; external fan+bond survive` | `ret_ok=True; deleted_0=True; ext_alive=True` | PASS |
| `Retention after return_fan (stage archive vs ordinary)` | `stage receipt retained; ordinary archive empty` | `stage_retained=True; ord_empty=True` | PASS |

## 3. Read-Only SHA-256 Verification (Pre == Post)

| File | SHA-256 |
| --- | --- |
| `SHADOWS-SPACE-001-index.md` | `657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a` |
| `SHADOWS-SPACE-001-phase1-rational.md` | `5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5` |
| `SHADOWS-SPACE-001-phase2-composition.md` | `8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59` |
| `SHADOWS-SPACE-001-phase3-analytic.md` | `ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8` |
| `SHADOWS-SPACE-001-phase4-regimes.md` | `608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d` |
| `SHADOWS-SPACE-001-phase5-sep-zero.md` | `d7ddfc7a5c46f7d562f52b6dfae0b0487953f5825984eeb793d2a3eeee6d588e` |
| `ext_sep_zero_test.py` | `ee7bf8952e5683c121d19bf30a8128ac2ccb9707cb3e74502c8b17ebcdeb0009` |

## 4. Next Steps

1. **Next Falsification Check (Depth):** Test nested/multi-producer diamond unwinds (producer `Z1`, `Z2` with overlapping consumer lifecycles and a failed mid-stage `return_fan` due to an external bond) to verify rollback/refusal invariants under partial bonds.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Open the remaining two Phase 4 analytic root extensions under the six-condition gate: **series tail** (`exp_tail` / width vs. tolerance) and **alternating arctan remainder** (`atan_bound` / `pi_bound`), followed by downstream **branch bit** and **trig certificates** (`E1`–`E4`).
