#!/usr/bin/env python3
"""Flat O(1)-depth SHA-256 verifier for GLOBAL-MANIFEST-423.json (and any manifest via --manifest).

Eliminates deep nested subprocess chains for fast, deterministic verification.
Zero floats. Zero mutation.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=pathlib.Path, default=HERE / "GLOBAL-MANIFEST-423.json")
    args = parser.parse_args()

    data = json.loads(args.manifest.read_text(encoding="utf-8"))
    entries = data["files"]
    expected = data["count"]
    bad = []
    for e in entries:
        p = pathlib.Path(e["path"])
        if not p.is_file():
            bad.append(f"MISSING:{p.name}")
        elif sha256_file(p) != e["sha256"]:
            bad.append(f"MISMATCH:{p.name}")

    ok = (len(entries) == expected) and not bad
    print(f"FLAT_SHA256_GATE {args.manifest.name}: {'PASS' if ok else 'FAIL'} ({len(entries)}/{expected})")
    if bad:
        print("ERRORS:", ", ".join(bad))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
