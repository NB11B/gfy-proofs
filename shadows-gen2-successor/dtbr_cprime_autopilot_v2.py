#!/usr/bin/env python3
"""SHADOWS-SPACE-001 — Closed-Loop `C'` Autopilot v2 (`--promote` support).

Extends `dtbr_cprime_autopilot.py` without mutating the locked file in `GLOBAL-MANIFEST-962.json`.
When `--promote` is passed, writes a deterministic queue JSON and invokes `dtbr_queue_runner.py`
to lock surviving candidates cleanly.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import dtbr_cprime_autopilot as ap  # noqa: E402


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-batch", type=int, default=2)
    parser.add_argument("--receipt-out", type=pathlib.Path, default=HERE / "dtbr_cprime_autopilot_v2_receipts.json")
    parser.add_argument("--promote", action="store_true")
    parser.add_argument("--start-manifest-count", type=int, default=962)
    parser.add_argument("--start-rosetta-in", type=str, default="dtbr_rosetta_stone_v89_wp1016.json")
    parser.add_argument("--wp-label", type=str, default="wp_auto")
    args = parser.parse_args()

    dag = json.loads(ap.DAG_V6.read_text(encoding="utf-8"))
    env = os.environ.copy()
    env["LEAN_PATH"] = ap.OLEAN

    survivors = []
    results = []
    for c in ap.build_candidates()[: args.max_batch]:
        pre_ok = bool(c["prefilter"]())
        ax = ap.check_axioms(c["lean_file"], c["theorems"], env)
        drop = ap.check_hypothesis_drop(c["drop_name"], c["drop_code"], env)
        ok = pre_ok and ax["ok"] and drop["rejected"]
        entry = {
            "id": c["id"],
            "lean_file": str(c["lean_file"]),
            "lean_sha256": ap.sha256_file(c["lean_file"]),
            "theorems": c["theorems"],
            "status": "SURVIVED" if ok else "QUARANTINED",
            "axioms_ok": ax["ok"],
            "drop_rejected": drop["rejected"],
        }
        results.append(entry)
        if ok:
            survivors.append(entry)
        print(f"  {c['id']:28s}: status={entry['status']} axioms_ok={ax['ok']} drop_rej={drop['rejected']}")

    promo_result = None
    if args.promote and survivors:
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
            queue = {
                "start_manifest_count": args.start_manifest_count,
                "start_rosetta_in": args.start_rosetta_in,
                "items": [
                    {
                        "id": s["id"],
                        "wp_label": args.wp_label,
                        "lean_file": s["lean_file"],
                        "theorems": s["theorems"],
                        "extra": [s["lean_file"]],
                    }
                    for s in survivors
                ],
            }
            json.dump(queue, tf, indent=2)
            qpath = pathlib.Path(tf.name)
        try:
            r = subprocess.run(
                ["python3", str(HERE / "dtbr_queue_runner.py"),
                 "--queue", str(qpath),
                 "--receipt-out", str(HERE / f"dtbr_{args.wp_label}_auto_queue.json"),
                 "--max-batch", str(len(survivors))],
                env=env, capture_output=True, text=True, timeout=None,
            )
            promo_result = {"rc": r.returncode, "stdout": r.stdout.strip()[:400]}
        finally:
            qpath.unlink(missing_ok=True)

    receipt = {
        "ticket": "SHADOWS-SPACE-001-CPRIME-AUTOPILOT-V2",
        "float_free": True,
        "rng_free": True,
        "dag_modules": dag["module_count"],
        "dag_edges": dag["real_import_edges"],
        "survivor_count": len(survivors),
        "promote_requested": args.promote,
        "promotion": promo_result,
        "results": results,
    }
    args.receipt_out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"CPRIME_AUTOPILOT_V2_OK: survivors={len(survivors)}/{len(results)} sha256={ap.sha256_file(args.receipt_out)}")
    return 0 if len(survivors) == len(results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
