#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Deterministic Queue Runner (`dtbr_queue_runner.py`).

Wraps `dtbr_pipeline_v2.py` + `verify_all_flat.py` with three hard circuit breakers:
  1. Queue exhausted -> clean exit 0, summary receipt emitted.
  2. Any gate failure (Lean compile error, axiom leak, Rosetta guard trip, or SHA mismatch)
     -> halt immediately, quarantine failed item under 3-way UNFINISHED taxonomy, leave last
     locked manifest untouched!
  3. Max batch cap (`--max-batch`) -> stop deterministically after N promotions.

Pure Python stdlib (zero floats, zero RNG, `timeout=None` on all Lean 4 invocations).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import subprocess

HERE = pathlib.Path(__file__).resolve().parent


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_queue(queue_path: pathlib.Path, receipt_out: pathlib.Path, max_batch: int = 5) -> dict:
    qdata = json.loads(queue_path.read_text(encoding="utf-8"))
    prev_count = qdata["start_manifest_count"]
    rosetta_in = qdata["start_rosetta_in"]
    items = qdata["items"]

    promoted = []
    quarantined = []
    halt_reason = "QUEUE_EXHAUSTED"

    for idx, item in enumerate(items):
        if len(promoted) >= max_batch:
            halt_reason = "MAX_BATCH_CAP"
            break
        manifests_before = sorted(p.name for p in HERE.glob("GLOBAL-MANIFEST-*.json"))
        cmd = [
            "python3", str(HERE / "dtbr_pipeline_v2.py"),
            "--prev-count", str(prev_count),
            "--wp-label", item["wp_label"],
            "--lean-file", item["lean_file"],
            "--theorems", *item["theorems"],
            "--extra", *item.get("extra", [item["lean_file"]]),
        ]
        if item.get("rosetta_out"):
            cmd.extend([
                "--rosetta-in", str(HERE / rosetta_in),
                "--rosetta-out", str(HERE / item["rosetta_out"]),
                "--rosetta-version", item["rosetta_version"],
                "--rosetta-entries-json", item["rosetta_entries_json"],
            ])

        r = subprocess.run(cmd, cwd=str(HERE), capture_output=True, text=True, timeout=None)
        if r.returncode != 0:
            manifests_after = sorted(p.name for p in HERE.glob("GLOBAL-MANIFEST-*.json"))
            quarantined.append({
                "id": item["id"],
                "wp_label": item["wp_label"],
                "rc": r.returncode,
                "taxonomy": item.get("failure_taxonomy", "UNDECIDED_BUDGET"),
                "zero_partial_manifest_writes": manifests_before == manifests_after,
                "error_excerpt": (r.stdout + "\n" + r.stderr).strip()[:400],
            })
            halt_reason = "GATE_FAILURE_CIRCUIT_BREAKER"
            break

        # Extract promoted manifest count and verify with flat O(1) gate
        new_count = None
        for line in r.stdout.splitlines():
            if line.startswith("PROMOTED GLOBAL-MANIFEST-"):
                new_count = int(line.split("GLOBAL-MANIFEST-")[1].split(".json")[0])
                break
        assert new_count is not None, f"Could not parse promoted manifest count from:\n{r.stdout}"
        rf = subprocess.run(
            ["python3", str(HERE / "verify_all_flat.py"), "--manifest", str(HERE / f"GLOBAL-MANIFEST-{new_count}.json")],
            capture_output=True, text=True, timeout=None,
        )
        if rf.returncode != 0:
            quarantined.append({
                "id": item["id"],
                "wp_label": item["wp_label"],
                "rc": rf.returncode,
                "taxonomy": "ARITHMETIC_OBSTRUCTION",
                "error_excerpt": (rf.stdout + "\n" + rf.stderr).strip()[:400],
            })
            halt_reason = "FLAT_SHA_GATE_FAILURE"
            break

        promoted.append({
            "id": item["id"],
            "wp_label": item["wp_label"],
            "manifest": f"GLOBAL-MANIFEST-{new_count}.json",
            "manifest_sha256": sha256_file(HERE / f"GLOBAL-MANIFEST-{new_count}.json"),
        })
        prev_count = new_count
        if item.get("rosetta_out"):
            rosetta_in = item["rosetta_out"]

    receipt = {
        "ticket": qdata.get("ticket", "SHADOWS-SPACE-001-QUEUE"),
        "float_free": True,
        "rng_free": True,
        "halt_reason": halt_reason,
        "promoted_count": len(promoted),
        "quarantined_count": len(quarantined),
        "promoted": promoted,
        "quarantined": quarantined,
    }
    receipt_out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--queue-json", type=pathlib.Path, required=True)
    parser.add_argument("--receipt-out", type=pathlib.Path, required=True)
    parser.add_argument("--max-batch", type=int, default=5)
    args = parser.parse_args()

    rec = run_queue(args.queue_json, args.receipt_out, max_batch=args.max_batch)
    print(json.dumps(rec, indent=2))
    return 0 if rec["halt_reason"] in ("QUEUE_EXHAUSTED", "MAX_BATCH_CAP") else 2


if __name__ == "__main__":
    raise SystemExit(main())
