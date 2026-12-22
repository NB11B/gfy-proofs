#!/usr/bin/env python3
"""SHADOWS-SPACE-001 — Negative Controls for `extract_lean_import_dag.py` (missing + cyclic import)."""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
EXTRACTOR = HERE / "extract_lean_import_dag.py"


def run_on_dir(tmp_dir: pathlib.Path, out_json: pathlib.Path) -> subprocess.CompletedProcess:
    src = EXTRACTOR.read_text(encoding="utf-8")
    patched = src.replace(
        'SPINE_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_core_spine")',
        f'SPINE_DIR = pathlib.Path("{tmp_dir}")',
    ).replace(
        'OUT_JSON = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor/dtbr_spine_import_dag.json")',
        f'OUT_JSON = pathlib.Path("{out_json}")',
    )
    script = tmp_dir / "_run_ext.py"
    script.write_text(patched, encoding="utf-8")
    return subprocess.run(["python3", str(script)], capture_output=True, text=True)


def main() -> int:
    with tempfile.TemporaryDirectory() as td1:
        d1 = pathlib.Path(td1)
        (d1 / "A.lean").write_text("import MissingGhost\n", encoding="utf-8")
        r1 = run_on_dir(d1, d1 / "out.json")
        missing_rejected = (r1.returncode != 0 and "MissingGhost" in (r1.stdout + r1.stderr))

    with tempfile.TemporaryDirectory() as td2:
        d2 = pathlib.Path(td2)
        (d2 / "A.lean").write_text("import B\n", encoding="utf-8")
        (d2 / "B.lean").write_text("import A\n", encoding="utf-8")
        r2 = run_on_dir(d2, d2 / "out.json")
        cycle_rejected = (r2.returncode != 0 and "Cycle detected" in (r2.stdout + r2.stderr))

    receipt = {
        "ticket": "SHADOWS-SPACE-001-SPINE-NEG-CONTROLS",
        "float_free": True,
        "rng_free": True,
        "missing_import_rc": r1.returncode,
        "missing_import_rejected": missing_rejected,
        "cyclic_import_rc": r2.returncode,
        "cyclic_import_rejected": cycle_rejected,
        "all_ok": bool(missing_rejected and cycle_rejected),
    }
    out = HERE / "dtbr_spine_neg_controls_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"SPINE_NEG_CONTROLS: all_ok={receipt['all_ok']} missing_rej={missing_rejected} cycle_rej={cycle_rejected} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if receipt["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
