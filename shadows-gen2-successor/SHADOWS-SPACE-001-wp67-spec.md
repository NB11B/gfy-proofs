# SHADOWS-SPACE-001 — Work Package 6.7 Spec: Two-Module `.olean` Import Chain Leak Test

## 1. Purpose

Work Package 6.7 tests cross-module axiom propagation across **two compiled `.olean` hops** (`Wrapper -> MidHelper.olean -> Leaf.olean`) in Lean 4.37.1, after locking WP 6.5 and WP 6.6 in **WP 9.7** (`GLOBAL-MANIFEST-149.json`, keeping WP 8.11 paused).

Every wrapper contains zero banned keywords in its own source text, compiles cleanly (`lean_rc = 0`), and carries exact `C′` / `log_scale_ok = True`:

| chain_id | lean_rc | axioms_ok | bad_axioms | Arm A admitted | Arm B admitted |
| --- | ---: | --- | --- | --- | --- |
| `two_mod_clean_decide` | `0` | `True` | `(none)` | `True` | `True` |
| `two_mod_tainted_sorry` | `0` | `False` | `sorryAx` | `False` | `True` |
| `two_mod_tainted_native_decide` | `0` | `False` | `NativeLeafV5.leaf_fact._native.native_decide.ax_1_1` | `False` | `True` |

## 2. Verification & Invariants

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`471abfd5051164b20afdfd3867cf16ce6d2874936ea7b3c677926008d8e7e8a9`) and candidate sequence SHA-256 (`7ba04ef2a6f5d8ba49dda4d7384ebbb92f0f1273a1aaa6ad789172278f7be2af`).
- **Float/RNG freedom:** Static AST confirmed `0` float literals, `0` `float()` calls, and stdlib + `fractions.Fraction` imports only.
- **Immutability:** All `152` protected files (`149` locked + `3` WP 9.7 runners) verified unchanged before and after execution.
