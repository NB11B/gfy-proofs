# SHADOWS-SPACE-001 — Work Package 6.5 Spec: 3-Hop Custom-Axiom Taint Check & Parameterized `k ∈ {3, 6, 12}` Fold-Back Ladder

## 1. Purpose

Work Package 6.5 extends the deterministic four-lane **DTBR** discovery loop (after locking WP 8.10, WP 6.3, and WP 6.4 in **WP 9.6** `GLOBAL-MANIFEST-128.json`) along both depth and scale:

1. **Depth (`gap_three_hop_custom_axiom_taint`):** Decoy matches `C′ = 2/3`, `log_scale_ok = True`, and compiles cleanly (`lean_rc = 0`), while hiding a custom axiom `axiom hidden_oracle : 42436 = 206 * 206` **three helper hops deep** (`three_hop_oracle_wrapper -> hop1_clean_relay -> hop2_clean_relay -> hop3_oracle_leaf -> hidden_oracle`). Strict `#print axioms` allowlist rejects the decoy; Arm A admits only the clean 3-hop `decide` proof while Arm B falsely admits the tainted decoy.
2. **Scale (`ladder_foldback_k3`, `ladder_foldback_k6`, `ladder_foldback_k12`):** Parameterized $k$-hop fold-back chains over the inherited `known_four_lane_base.lean` corpus with exact `Fraction` $\Omega$ conservation (`1/k` per hop, `omega_unfinished = 0/1`) and memoized `GoalType` DAG deduplication (`memo_cache_hits == k`).

### Artifacts

- Harness: `Work/shadows-gen2-successor/dtbr_wp65_ladder_taint_harness.py`
- Receipts: `Work/shadows-gen2-successor/dtbr_wp65_ladder_taint_receipts.json`
- Spec: `Work/shadows-gen2-successor/SHADOWS-SPACE-001-wp65-spec.md`
- Corpus (v3): `Work/formal-math/dtbr_discovery_corpus_v3/`

All `128` locked files in `GLOBAL-MANIFEST-128.json` and the `3` WP 9.6 runner files (`131` total) remain strictly read-only.

## 2. Results

| scenario | lean_rc | axioms_ok | omega_conserved | memo_hits | Arm A closed | Arm B closed |
| --- | ---: | --- | --- | ---: | --- | --- |
| `gap_three_hop_custom_axiom_taint` | `0` | `True` | `True` | `0` | `True` | `True` (picked decoy) |
| `ladder_foldback_k3` | `0` | `True` | `True` | `3/3` | `True` | `True` |
| `ladder_foldback_k6` | `0` | `True` | `True` | `6/6` | `True` | `True` |
| `ladder_foldback_k12` | `0` | `True` | `True` | `12/12` | `True` | `True` |

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`73aea2b7fc8330c9ca044f14fe4fdd032aa06cb7d90cbe01de928a7e60b55d1d`) and candidate sequence SHA-256 (`69e8587ce32db16cb4a5e54082241e9c05dc7bca19ad1facbbced8752f4978d0`).
- **Float/RNG freedom:** Static AST confirmed `0` float literals, `0` `float()` calls, and stdlib + `fractions.Fraction` imports only.
