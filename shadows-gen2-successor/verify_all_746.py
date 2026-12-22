#!/usr/bin/env python3
"""WP 9.96: Cumulative global regression gate over all 746 locked artifacts.
Generated deterministically by dtbr_pipeline_v2.py. Zero floats. Zero mutation.
"""
from __future__ import annotations
import hashlib, json, pathlib, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-746.json"

def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != 746 or data.get("count") != 746:
        return (False, f"expected 746 entries, found {len(entries)}")
    bad = [
        f"MISSING:{pathlib.Path(e['path']).name}" if not pathlib.Path(e["path"]).is_file()
        else f"MISMATCH:{pathlib.Path(e['path']).name}"
        for e in entries
        if (not pathlib.Path(e["path"]).is_file()) or (sha256_file(pathlib.Path(e["path"])) != e["sha256"])
    ]
    return (not bad, "746/746 SHA-256 verified" if not bad else ", ".join(bad))

def stage_prior() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_739.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_739.py rc={res.returncode}")

def main() -> int:
    stages = [("Global SHA-256 lock", *stage_global_sha()), ("Prior 739-file gate", *stage_prior())]
    print("GLOBAL REGRESSION GATE — 746 Locked Artifacts (WP 9.96)")
    print()
    print("| Stage | Result | Detail |")
    print("|---|---|---|")
    all_ok = all(ok for _, ok, _ in stages)
    for name, ok, detail in stages:
        print(f"| {name} | {'PASS' if ok else 'FAIL'} | {detail} |")
    print()
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1

if __name__ == "__main__":
    raise SystemExit(main())
