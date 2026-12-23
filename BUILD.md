# Building GFY Proofs from Source

This repository is **100% standalone**: zero `Mathlib`, zero `sorry`, zero `native_decide`, zero floats.

## Prerequisites
- **Lean 4.37.1** (pinned in [`lean-toolchain`](lean-toolchain))
- **Python 3.10+**

## Quick Build & Axiom Audit
```bash
chmod +x build_all.sh
./build_all.sh
```

The script compiles `DTBRCore` → the core spine, post-5K/RR modules, all **60/60 MSC 2020** modules, and all **9 Stage 3 bridges** → then runs `#print axioms` on `Stage3SuperCapstone17` and `MSC60SuperCapstone`.

## Latest Locked Release
- **Tag:** `v4.2.0-stage3-cross-corpus-1536`
- **Manifest:** `shadows-gen2-successor/GLOBAL-MANIFEST-1536.json` (`1,536/1,536` SHA-256 verified)
- **Equation Ledger:** `shadows-gen2-successor/equations_db_v23.jsonl` (`5,186` verified equations)
- **Note on Historical Manifests:** `GLOBAL-MANIFEST-*.json` entries record their original absolute build paths as immutable audit metadata; verify them from the release inspection zip or via relative-path mapping.
