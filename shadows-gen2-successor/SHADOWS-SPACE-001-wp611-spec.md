# SHADOWS-SPACE-001 — Work Package 6.11 Spec: Cross-Domain Transfer (`3sum-apsp` `PowTable`)

## 1. Purpose

After locking **WP 6.10** behind **WP 9.10** (`GLOBAL-MANIFEST-188.json`), WP 6.11 validates **cross-domain transfer** of the four-lane DTBR representation and strict Lean 4 `#print axioms` referee outside the `Thirds / FreezeOrder / Coupling` family, targeting the pure model of `Work/formal-math/3sum-apsp/ThreeSumApsp/Lang/Lib/PowTable.lean` (`powList b L`, `powTableTime L = 17 * L + 8`).

## 2. Results

| check | lean_rc | axioms_ok | expected |
| --- | ---: | --- | --- |
| `DTBRCrossDomainPowTable.length_powList` | `0` | `True` | admitted |
| `DTBRCrossDomainPowTable.powSum_geometric_identity` | `0` | `True` | admitted |
| `DTBRCrossDomainPowTable.powTableTime_strict_mono` | `0` | `True` | admitted |
| `DTBRCrossDomainPowTable.powTableTime_step_conservation` | `0` | `True` | admitted |
| `bad_powTableTime_sublinear` | `1` | `False` | rejected (`rc != 0`) |

- **Exact 4-lane sweep:** `12/12` rows across `b ∈ {2, 3, 4}` × `L ∈ {1, 4, 8, 16}` verified `(b - 1) * powSum b L + 1 = b^L` and simplex normalization `sum(w) == 1/1` with zero floats.
- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`3e5e8776f9424370b987f2c98e67cbbe7a882888e1ea711682d34ba66d864108`) and candidate sequence SHA-256 (`039fa088a27ff322758cb7580a5127bac1f090af5a9fb842b1fc22bf5e5c8642`).
- **Immutability:** `make -f Makefile.all188 verify-all-188` exited `0` (`188/188 SHA-256 verified`); all `191` protected files (`188` locked + `3` WP 9.10 runners) verified unchanged.
