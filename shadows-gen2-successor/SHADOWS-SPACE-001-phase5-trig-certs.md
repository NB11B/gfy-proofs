# SHADOWS-SPACE-001 — Phase 5 Extension (Work Package 5.5): `trig certificates (E1–E4)`

> **Extension tag:** `EXT-PHASE5-TRIG-CERTS-OUTSIDE-DTBR`
> **Companion script:** `Work/shadows-gen2-successor/ext_trig_certs_test.py`
> **Script SHA-256:** `34f641c0f47f06d7b4e8155233dd8d11ddeb117e2b02aa244d237ca77edcdb39`
> **Run status:** `python3 ext_trig_certs_test.py` — exit code `0` (`5/5` checks passed)

This note specifies and logs the final downstream Phase 3 extension outside the frozen `D/T/B/R` rule set: **`trig certificates (E1–E4)`** across all 11 coordinates of the locked residual vector. It completes the full Phase 5 extension suite while keeping `SHADOWS-SPACE-001-index.md`, Phases 1–4, and all 17 prior locked artifacts strictly read-only.

## 1. Declared Host Inputs & Gate Compliance

- **Single downstream target:** `trig certificates (E1–E4)` only.
- **Named host inputs:**
  1. Upstream Phase 5 roots: `sep_zero`, `series_tail`, `arctan_rem`.
  2. Phase 1 fibers: `phase1_sign_fiber`, `phase1_operand_order_fiber`, `phase1_denominator_guard`.
- **Phase 2 storage block respected:** No stage table, retained-receipt map, or owner-to-stage index is introduced. `TrigCertReceipt` is a frozen stateless dataclass.
- **Exact rationals only:** `fractions.Fraction`; float inputs raise `TypeError`.

## 2. Locked 11-Component Vector & 3-Channel Partition

- **Hausdorff (6):** `E1.sine` (`1/162`), `E1.cosine` (`1/18`), `E2.order` (`4061/6432`), `E3.sign` (`667717159/1020366720`), `E4.cosine` (`17/18`), `E4.cosh` (`1303/1206`).
- **Width, `tested − threshold` (2):** `E1.width.loose` (`-2/45`, meets `1/10`), `E1.width.strict` (`1/180`, misses `1/20`).
- **Norm, `tested − threshold` (3):** `E3.norm` (`4`), `E4.norm.cosine` (`289/324`), `E4.norm.cosh` (`42436/40401`), each against `0`.

## 3. Test Results (Read-Only Against Frozen `shadow_complex_eml.py` + Both `C′` Entrypoints)

| Test Case | Expected | Observed | Result |
| --- | --- | --- | --- |
| `Locked 11-component vector recomputation` | `11/11 exact Fraction matches` | `11/11 matched` | PASS |
| `3-channel partition (no sign folding)` | `Hausdorff=6, Width=2 (-2/45, 1/180), Norm=3 (>0)` | `H=6, W=2, N=3, signs_ok=True` | PASS |
| `Frozen E1 verify_trig & E4 over checks` | `E1 good PASS / bad CertificateError; E4 good PASS / bad Unresolved` | `E1=(True,CertificateError); E4=(True,Unresolved)` | PASS |
| `C' exact parity (all 11 locked coordinates)` | `standalone=11/11; live=11/11` | `standalone=11/11; live=11/11` | PASS |
| `Float rejection (both guards)` | `2/2 TypeError on float` | `2/2 raised TypeError` | PASS |

## 4. Read-Only SHA-256 Verification (Pre == Post)

All 17 prior locked files matched byte-for-byte (`SHADOWS-SPACE-001-index.md`, Phases 1–4, Option B, Option A, WP 5.2, WP 5.3, `C′` parity cross-check, and WP 5.4).

## 5. Next Steps

The entire Phase 5 extension suite (Option B, Option A, WP 5.2, WP 5.3, `C′` parity, WP 5.4, and WP 5.5) is now verified and locked:

1. **Next Falsification Check (Depth):** Run an end-to-end replay check recomputing `E2.order` (`sinh(1/3)`), `E3.sign` (`exp(±i/3) / (±2i)`), and `E4.cosh` (`tanh(1/3)`) directly from frozen `shadow_complex_eml.py` AST calls rather than literal endpoints.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Roll the locked Phase 5 hash ledger into a **Revision 03 whitepaper addendum** or pivot to the `RESEARCH-PROGRAM.md` **Lean unfinished-binary thirds** ticket.
