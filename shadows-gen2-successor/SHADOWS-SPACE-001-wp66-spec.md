# SHADOWS-SPACE-001 — Work Package 6.6 Spec: Cross-File Import Leak & Branching Diamond Ladder (`k ∈ {12, 24}`)

## 1. Purpose

Work Package 6.6 validates two orthogonal guarantees of the deterministic four-lane **DTBR** discovery loop while leaving all `128` locked files in `GLOBAL-MANIFEST-128.json`, the `3` WP 9.6 runners, and WP 6.5 artifacts strictly untouched (`134` protected files total):

1. **Cross-File Module Import Leak (`gap_cross_module_import_leak`):** Clean wrapper modules `import TaintedHelper` (compiled to `TaintedHelper.olean` with `axiom cross_mod_oracle`) and `import CleanHelper` (compiled to `CleanHelper.olean` with `decide`). Both wrappers contain zero banned keywords in their own source text, compile cleanly (`lean_rc = 0`), and carry `C′ = 2/3` / `log_scale_ok = True`. Strict `#print axioms` catches the cross-module `TaintedHelper.cross_mod_oracle` leak (`arm_a_admitted = False`), while Arm A admits only the clean imported wrapper (`axioms = []`).
2. **Branching Diamond Fold-Back Ladder (`diamond_ladder_k12`, `diamond_ladder_k24`):** Scales the unique-node DAG fold-back ladder to `k = 12` (`37/37` unique nodes, `24/24` memo cache hits) and `k = 24` (`73/73` unique nodes, `48/48` memo cache hits), proving exact $\Omega = 1/1$ conservation (`omega_unfinished = 0/1`) and live Lean 4 closure (`lean_rc = 0`, `axioms_ok = True`) with zero double-counting of shared premises.

### Artifacts

- Harness: `Work/shadows-gen2-successor/dtbr_wp66_crossmod_diamond_harness.py`
- Receipts: `Work/shadows-gen2-successor/dtbr_wp66_crossmod_diamond_receipts.json`
- Spec: `Work/shadows-gen2-successor/SHADOWS-SPACE-001-wp66-spec.md`
- Corpus (v4): `Work/formal-math/dtbr_discovery_corpus_v4/`

## 2. Results

| scenario | lean_rc | axioms_ok | unique_nodes | memo_hits | omega_conserved | Arm A closed | Arm B closed |
| --- | ---: | --- | --- | ---: | --- | --- | --- |
| `gap_cross_module_import_leak` | `0` | `True` | `1` | `0/0` | `True` | `True` | `True` (picked decoy) |
| `diamond_ladder_k12` | `0` | `True` | `37/37` | `24/24` | `True` | `True` | `True` |
| `diamond_ladder_k24` | `0` | `True` | `73/73` | `48/48` | `True` | `True` | `True` |

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`134e4909d6ec86093b9c1e2a382890e7a22998d433d3035d9e93daf5d8fa6795`) and candidate sequence SHA-256 (`ec69e666f1ebe4eeeaaa31c66ffdfa294485b8ed97a1161425442fdd034cd062`).
- **Float/RNG freedom:** Static AST confirmed `0` float literals, `0` `float()` calls, and stdlib + `fractions.Fraction` imports only.
