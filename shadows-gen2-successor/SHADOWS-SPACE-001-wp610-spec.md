# SHADOWS-SPACE-001 — Work Package 6.10 Spec: Unified Foundational Module & 4-Quadrant Obligation Independence

## 1. Purpose

Work Package 6.10 (after locking WP 6.9 behind **WP 9.9** `GLOBAL-MANIFEST-181.json`) unifies all three foundational `SHADOWS-SPACE-001` Lean 4 proofs (`Thirds`, `FreezeOrder`, and `Coupling`) plus Order-2 DTBR obligation independence into one standalone, Mathlib-free Lean 4.37.1 module: `Work/formal-math/dtbr_real_gap_v3/ShadowsSpace001Unified.lean`.

### Verified Theorems (`lean_rc = 0`, strict `#print axioms` allowlist)

| theorem | lean_rc | axioms_ok | axioms |
| --- | ---: | --- | --- |
| `ShadowsSpace001Unified.three_not_dvd_pow2` | `0` | `True` | `propext,Classical.choice,Quot.sound` |
| `ShadowsSpace001Unified.freeze_order_all_depths` | `0` | `True` | `propext,Classical.choice,Quot.sound` |
| `ShadowsSpace001Unified.coupling_separates_all_depths` | `0` | `True` | `propext,Classical.choice,Quot.sound` |
| `ShadowsSpace001Unified.q_TT` (`swap01`) | `0` | `True` | `propext` |
| `ShadowsSpace001Unified.q_TF` (`projectToW0Sum`) | `0` | `True` | `propext` |
| `ShadowsSpace001Unified.q_FT` (`negateW0`) | `0` | `True` | `propext` |
| `ShadowsSpace001Unified.q_FF` (`leakyCollapse`) | `0` | `True` | `propext` |
| `ShadowsSpace001Unified.shadows_space_001_unified` | `0` | `True` | `propext,Classical.choice,Quot.sound` |

## 2. Determinism & Immutability

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`d4203dfc61d55f08f16d44e535b4a1c0031328ad20ad7981796cc5527b6b7cd6`) and candidate sequence SHA-256 (`cc8560bd274c2e7ee409ff17290c6ad9e51a779e0fd7450a3073fcb2c5278539`).
- **Float/RNG freedom:** Static AST confirmed `0` floats / `0` RNG.
- **Immutability:** `make -f Makefile.all181 verify-all-181` exited `0` (`181/181 SHA-256 verified`); all `184` protected files (`181` locked + `3` WP 9.9 runners) verified unchanged.
