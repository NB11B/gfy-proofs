# SHADOWS-SPACE-001 — Work Package 6.16 Spec: Cross-Domain Transfer (`3sum-apsp` `Logs.lean`)

## 1. Purpose

Transfers the pure runtime bounds and arithmetic invariants of `Work/formal-math/3sum-apsp/ThreeSumApsp/Lang/Lib/Logs.lean` (`log2Time`, `clog2Time`, `cbrtCeilTime`, `cbrt_succ_cube_le_8n`, `halfCeil`, `halfTime`) into standalone, Mathlib-free Lean 4.37.1 (`dtbr_cross_domain_v4/logs_transfer.lean`).

## 2. Results

| check | lean_rc | axioms_ok | expected |
| --- | ---: | --- | --- |
| `DTBRCrossDomainLogs.log2Time_step_conservation` | `0` | `True` | admitted |
| `DTBRCrossDomainLogs.clog2Time_step_conservation` | `0` | `True` | admitted |
| `DTBRCrossDomainLogs.cbrtCeilTime_step_conservation` | `0` | `True` | admitted |
| `DTBRCrossDomainLogs.cbrt_succ_cube_le_8n` | `0` | `True` | admitted |
| `DTBRCrossDomainLogs.halfCeil_bounds` | `0` | `True` | admitted |
| `DTBRCrossDomainLogs.halfTime_le_linear` | `0` | `True` | admitted |
| `bad_halfCeil_underbound` | `1` | `False` | rejected (`rc != 0`) |

- **Exact sweep:** `81/81` rows (`h ∈ 0..64`, `c ∈ 1..16`) passed with zero floats.
- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`5fb04c07cb6423cde588a8c6d48b4e501eaed28e335d66dd8a897e7fa91b9004`) and candidate sequence SHA-256 (`ce516cb2826de1e2f2fdca8ac54a1b64b5b0d2b8539e5aa38b216fa746c70422`).
- **Immutability:** All `227` protected files (`224` locked + `3` WP 9.14 runners) verified unchanged.
