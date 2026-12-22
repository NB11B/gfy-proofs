# DTBRCore — GFY Proofs (*Go Find Your Proofs*)

![DTBR Unified Genesis Atlas v2](shadows-gen2-successor/dtbr_unified_genesis_atlas_v2.png)

A zero-`Mathlib`, zero-`sorry`, zero-`native_decide` Lean 4.37.1 foundation and deterministic equation ledger built from the four shadow primitives **`{D, T, B, R}`** (`DTBR4` over ℤ⁴). Every theorem is paired with a strict `#print axioms` allowlist audit (`[]` or `[propext, Classical.choice, Quot.sound]`) and a hypothesis-dropped negative control (`rc=1`), cryptographically locked into an immutable SHA-256 manifest chain.

> **Current Lock:** `GLOBAL-MANIFEST-1049.json` (`1,049/1,049` SHA-256 verified) · `gfy_proofs_v98.json` (minted from legacy `dtbr_rosetta_stone_v97_wp1024.json`, `114` canonical entries) · `equations_db.jsonl` (`113/113` backcheck PASS, `3/3` negative controls PASS)

## Repository Layout

* `formal-math/dtbr_core_spine/` — Root kernel `DTBRCore.lean`, pillar adapters, 4 cross-seam bridges (`SeamCombDIMACS`, `SeamHomologyProb`, `SeamLatticeDFA`, `SeamRNSWeightedDAG`), `AdapterChebyshevList.lean`, `AdapterProbabilityList.lean`, and single-audit capstone `MonographSpineCapstone25.lean` (`30` real `.olean` modules / `132` import edges / `23` `VerifiedStratum` instances).
* `gfy_proofs_v98.json` — `114` canonical cross-domain entries with four-lane readouts (immutable successor to historical `dtbr_rosetta_stone_v97_wp1024.json`).
* `equations_db.jsonl` & `eq_db_runner.py` — Canonical sorted equation ledger (`--seed`, `--backcheck`, `--query`, `--add`), with `3/3` negative controls in `test_eq_db_neg_wp6200.py`.
* `dtbr_cprime_autopilot.py` / `dtbr_cprime_autopilot_v2.py` — Closed-loop `C'` proof generator with `#print axioms` allowlist, 1/2/3-hop `.olean` taint rejection, and `--promote` circuit breaker.
* `dtbr_gpu_dimacs_cprime_wp6189.cu` — Authentic `C'` 32-prime (~992-bit) zero-float CUDA solver with on-device zero-skip, identity-weight bypass, and all `3/3` `fail_flag` bits verified fail-closed (`rc=4`).
* `test_matrix_unified_wp6196.py` — Unified 5-category `19/19` verification matrix (byte-identical across `PYTHONHASHSEED=11` and `999`).
* `KernelSpineExplorer_v6.html` — Standalone offline SVG DAG explorer (zero CDN calls).
* **Poster Suite (Inline SVG + Vector PDF + 5K PNG):** `dtbr_math_map`, `dtbr_ontology_map`, `dtbr_exploded_equations`, `dtbr_pascal_atlas`, `dtbr_unified_genesis_atlas`, and `dtbr_unified_genesis_atlas_v2`.

## Quick Verification

```bash
python3 verify_all_flat.py --manifest GLOBAL-MANIFEST-1049.json
python3 eq_db_runner.py --backcheck
python3 eq_db_runner.py --query --grep Chebyshev
PYTHONHASHSEED=11 python3 test_matrix_unified_wp6196.py
```

## License

`GPL-3.0-only`
