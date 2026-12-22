# SHADOWS-SPACE-001 — Work Package 6.9 Spec: Coupling Bridge (`invert_trajectory_exact` ↔ `ofThirdsState n`) & Order-2 Falsification Controls

## 1. Purpose

Work Package 6.9 (after locking WP 6.7 and WP 6.8 behind **WP 9.8** `GLOBAL-MANIFEST-171.json`) closes a second real unbridged gap in `Work/formal-math/` and falsifies non-conserving / non-inverse Order-2 operators:

1. **Real Gap 2 (`coupling_bridge_all_depths.lean`):** Couples `ShadowsSpace001Coupling.lean`'s `invert_trajectory_exact` with `ofThirdsState n` via `wireOfDepth n = List.replicate (2 * n) .D`, proving exact round-trip recovery (`invert_wire_of_depth_exact`), strict separation of all distinct depths `m ≠ n` (`coupling_separates_all_depths`), and collapse of `ratioTwoToOne` across all depths `m, n ≥ 1` (`no_depth_from_ratio_all_depths`).
2. **Order-2 Falsification Controls (`order2_refutations.lean`):** Proves `¬ OmegaConserved leakyOp` and `¬ IsInversePair collapseOp collapseOp` in Lean 4, and confirms Lean 4 rejects false claims `bad_leaky_conserved` and `bad_collapse_inverse` (`rc = 1`, `axioms_ok = False`).

## 2. Results

| check | lean_rc | axioms_ok | expected |
| --- | ---: | --- | --- |
| `DTBRRealGapV2.invert_wire_of_depth_exact` | `0` | `True` | admitted |
| `DTBRRealGapV2.coupling_separates_all_depths` | `0` | `True` | admitted |
| `DTBRRealGapV2.no_depth_from_ratio_all_depths` | `0` | `True` | admitted |
| `leakyOp_not_omega_conserved` | `0` | `True` | admitted (refutation) |
| `collapseOp_not_inverse_pair` | `0` | `True` | admitted (refutation) |
| `bad_leaky_conserved` | `1` | `False` | rejected (`rc != 0`) |
| `bad_collapse_inverse` | `1` | `False` | rejected (`rc != 0`) |

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`592370646ec112717c55993a4a38e3310630444cb387e39cfad23a00ffe00d81`) and candidate sequence SHA-256 (`6ae9986871f1737d4d3062e8e8a696c16aab594c3cb152a20333d74cfb6de088`).
- **Float/RNG freedom:** Static AST confirmed `0` floats / `0` RNG.
- **Immutability:** `make -f Makefile.all171 verify-all-171` exited `0` (`171/171 SHA-256 verified`); all `174` protected files (`171` locked + `3` WP 9.8 runners) verified unchanged.
