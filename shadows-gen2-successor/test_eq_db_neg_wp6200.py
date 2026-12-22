#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.200) — Negative Controls for `eq_db_runner.py --backcheck`.

Verifies `rc=1` and explicit error reporting on scratch copies of `equations_db.jsonl` for:
  (a) flipped `sha256_source` byte -> `sha_mismatches` non-empty
  (b) duplicate `rosetta_id` with conflicting VERIFIED vs REFUTED status -> `contradictions` non-empty
  (c) missing `lean_file` -> `missing_files` non-empty

Zero floats, zero RNG, byte-identical across PYTHONHASHSEED=11 and 999.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
RUNNER = HERE / "eq_db_runner.py"
DB = HERE / "equations_db.jsonl"


def run_case(tdir: pathlib.Path, name: str, rows: list[dict], check_key: str) -> dict:
    db_s = tdir / f"{name}.jsonl"
    rec_s = tdir / f"{name}_receipt.json"
    db_s.write_text("\n".join(json.dumps(r, sort_keys=True) for r in rows) + "\n", encoding="utf-8")
    r = subprocess.run(
        ["python3", str(RUNNER), "--backcheck", "--db", str(db_s), "--receipt-out", str(rec_s)],
        capture_output=True, text=True, timeout=None,
    )
    j = json.loads(rec_s.read_text(encoding="utf-8"))
    ok = (r.returncode == 1) and (j["all_ok"] is False) and (len(j[check_key]) >= 1)
    print(f"  {name:28s}: rc={r.returncode} {check_key}={len(j[check_key])} rejected={ok}")
    return {"name": name, "rc": r.returncode, "check_key": check_key, "hits": len(j[check_key]), "rejected": ok}


def main() -> int:
    base_rows = [json.loads(ln) for ln in DB.read_text(encoding="utf-8").splitlines() if ln.strip()]
    results = []
    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)

        # (a) Flipped sha256_source byte
        rows_a = [dict(r) for r in base_rows]
        s = rows_a[0]["sha256_source"]
        rows_a[0]["sha256_source"] = ("0" if s[0] != "0" else "1") + s[1:]
        results.append(run_case(tdir, "flipped_sha256_source", rows_a, "sha_mismatches"))

        # (b) Duplicate rosetta_id with conflicting status VERIFIED vs REFUTED
        rows_b = [dict(r) for r in base_rows]
        dup = dict(rows_b[0])
        dup["id"] = "EQ-9999"
        dup["status"] = "REFUTED"
        rows_b.append(dup)
        results.append(run_case(tdir, "contradictory_duplicate_rid", rows_b, "contradictions"))

        # (c) Missing lean_file
        rows_c = [dict(r) for r in base_rows]
        rows_c[0]["lean_file"] = str(tdir / "does_not_exist.lean")
        results.append(run_case(tdir, "missing_lean_file", rows_c, "missing_files"))

    all_ok = all(x["rejected"] for x in results)
    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.200-EQ-DB-NEG",
        "float_free": True,
        "rng_free": True,
        "all_rejected": all_ok,
        "results": results,
    }
    out = HERE / "dtbr_wp6200_eq_db_neg_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6200_EQ_DB_NEG: all_rejected={all_ok} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
