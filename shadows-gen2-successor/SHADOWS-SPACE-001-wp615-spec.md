# SHADOWS-SPACE-001 — Work Package 6.15 Spec: Probe-Collision Falsification & `tripleFace23` Closure

## 1. Purpose

1. **Probe-Collision Falsification:** `vertexIdOrMid` matches `id` identically on all 4 simplex vertices `{e0, e1, e2, e3}` (causing a false collision under weak vertex-only probes) yet diverges on `centroid = (1/4, 1/4, 1/4, 1/4)`. Lean 4's universal `∀ s : BaryState` referee rejects `bad_vertex_id_eq_id` (`rc = 1`) and proves `vertex_id_ne_id_at_centroid` (`rc = 0`).
2. **Genuine `tripleFace23` (`1/3`) Closure:** Adding `tripleFace23` achieves exact `L1 = 0/1` to `(2/3, 1/3, 0, 0)`, conserves `Ω` identically on every `BaryState`, and passes live Lean 4 with clean `#print axioms`.

## 2. Results

| check | lean_rc | axioms_ok | expected |
| --- | ---: | --- | --- |
| `DTBRAutoMetaV2.vertex_id_ne_id_at_centroid` | `0` | `True` | admitted |
| `DTBRAutoMetaV2.tripleFace23_reaches_thirds_at_e0` | `0` | `True` | admitted |
| `DTBRAutoMetaV2.tripleFace23_omega_conserved` | `0` | `True` | admitted |
| `bad_vertex_id_eq_id` | `1` | `False` | rejected (`rc != 0`) |

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`a38a986ed4e11dcd97f64d9677e285e06e94aeacbfcebe35a9620580908adc84`) and candidate sequence SHA-256 (`e1785ad6221d7f435e92d77482b604460df3c0096c960608534cefccc283505a`).
- **Float/RNG freedom:** Static AST confirmed `0` floats / `0` RNG.
- **Immutability:** All `219` protected files (`212` locked + `3` WP 9.13 + `4` WP 6.14) verified unchanged.
