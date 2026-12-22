#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Automated Manifest & Lean 4 Referee Pipeline (`dtbr_pipeline.py`).

Pure Python stdlib (zero floats, zero RNG, `timeout=None` on all Lean 4 invocations).
Automates:
  1. Verifying a Lean 4 file + `#print axioms` strict allowlist (`{propext, Classical.choice, Quot.sound}` or empty).
  2. Promoting the previous `GLOBAL-MANIFEST-P.json` + prior runners + new files into `GLOBAL-MANIFEST-N.json`,
     `verify_all_N.py`, and `Makefile.allN`.
  3. Optionally running `make -f Makefile.allN verify-all-N` to verify 100% SHA-256 lock + chained regression gate.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_lean_axioms(lean_file: pathlib.Path, theorems: list[str]) -> dict:
    src = lean_file.read_text(encoding="utf-8")
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    rf = subprocess.run([lean_cmd, str(lean_file)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=None)
    if rf.returncode != 0:
        raise RuntimeError(f"Lean compile failed for {lean_file}:\n{rf.stdout}\n{rf.stderr}")
    checks = {}
    for t in theorems:
        ra = subprocess.run([lean_cmd, "--stdin"], input=src + f"\n#print axioms {t}\n", capture_output=True, text=True, timeout=None)
        out = (ra.stdout + "\n" + ra.stderr).strip()
        m = AXIOMS_RE.search(out)
        axioms = [x.strip() for x in m.group(1).split(",") if x.strip()] if m else ([] if NO_AXIOMS_RE.search(out) else ["PARSE_ERROR"])
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if ra.returncode != 0 or bad:
            raise RuntimeError(f"Axiom allowlist failure on {t}: {axioms}")
        checks[t] = {"lean_rc": rf.returncode, "axioms": axioms, "axioms_ok": True}
    return {"lean_file": str(lean_file), "lean_sha256": sha256_file(lean_file), "theorems": checks, "all_ok": True}


def promote_manifest(prev_count: int, wp_label: str, extra_files: list[pathlib.Path]) -> tuple[pathlib.Path, pathlib.Path, pathlib.Path, int]:
    prev_manifest = HERE / f"GLOBAL-MANIFEST-{prev_count}.json"
    prev_data = json.loads(prev_manifest.read_text(encoding="utf-8"))
    entries = list(prev_data["files"])
    seen = {e["path"] for e in entries}

    to_add = [
        prev_manifest,
        HERE / f"verify_all_{prev_count}.py",
        HERE / f"Makefile.all{prev_count}",
        *extra_files,
    ]
    for p in to_add:
        sp = str(p.resolve())
        if sp in seen:
            raise ValueError(f"Duplicate manifest entry: {sp}")
        if not p.is_file():
            raise FileNotFoundError(f"Missing file for manifest: {sp}")
        entries.append({"path": sp, "sha256": sha256_file(p)})
        seen.add(sp)

    new_count = len(entries)
    manifest_path = HERE / f"GLOBAL-MANIFEST-{new_count}.json"
    verifier_path = HERE / f"verify_all_{new_count}.py"
    makefile_path = HERE / f"Makefile.all{new_count}"

    manifest_path.write_text(
        json.dumps({"manifest": manifest_path.name, "work_package": wp_label, "count": new_count, "files": entries}, indent=2) + "\n",
        encoding="utf-8",
    )

    verifier_src = f'''#!/usr/bin/env python3
"""{wp_label}: Cumulative global regression gate over all {new_count} locked artifacts.
Generated deterministically by dtbr_pipeline.py. Zero floats. Zero mutation.
"""
from __future__ import annotations
import hashlib, json, pathlib, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "{manifest_path.name}"

def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stage_global_sha() -> tuple[bool, str]:
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries = data["files"]
    if len(entries) != {new_count} or data.get("count") != {new_count}:
        return (False, f"expected {new_count} entries, found {{len(entries)}}")
    bad = [
        f"MISSING:{{pathlib.Path(e['path']).name}}" if not pathlib.Path(e["path"]).is_file()
        else f"MISMATCH:{{pathlib.Path(e['path']).name}}"
        for e in entries
        if (not pathlib.Path(e["path"]).is_file()) or (sha256_file(pathlib.Path(e["path"])) != e["sha256"])
    ]
    return (not bad, "{new_count}/{new_count} SHA-256 verified" if not bad else ", ".join(bad))

def stage_prior() -> tuple[bool, str]:
    res = subprocess.run([sys.executable, str(HERE / "verify_all_{prev_count}.py")], capture_output=True, text=True)
    return (res.returncode == 0, f"verify_all_{prev_count}.py rc={{res.returncode}}")

def main() -> int:
    stages = [("Global SHA-256 lock", *stage_global_sha()), ("Prior {prev_count}-file gate", *stage_prior())]
    print("GLOBAL REGRESSION GATE — {new_count} Locked Artifacts ({wp_label})")
    print()
    print("| Stage | Result | Detail |")
    print("|---|---|---|")
    all_ok = all(ok for _, ok, _ in stages)
    for name, ok, detail in stages:
        print(f"| {{name}} | {{'PASS' if ok else 'FAIL'}} | {{detail}} |")
    print()
    print(f"Overall exit code: {{0 if all_ok else 1}}")
    return 0 if all_ok else 1

if __name__ == "__main__":
    raise SystemExit(main())
'''
    verifier_path.write_text(verifier_src, encoding="utf-8")
    makefile_path.write_text(f".PHONY: verify-all-{new_count}\n\nverify-all-{new_count}:\n\tpython3 verify_all_{new_count}.py\n", encoding="utf-8")
    return (manifest_path, verifier_path, makefile_path, new_count)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--prev-count", type=int, required=True)
    parser.add_argument("--wp-label", required=True)
    parser.add_argument("--extra", nargs="*", default=[])
    parser.add_argument("--lean-file", type=pathlib.Path, default=None)
    parser.add_argument("--theorems", nargs="*", default=[])
    parser.add_argument("--run-gate", action="store_true")
    args = parser.parse_args()

    if args.lean_file is not None:
        lr = check_lean_axioms(args.lean_file, args.theorems)
        print(f"LEAN_OK {lr['lean_file']} sha256={lr['lean_sha256']}")
        for t, info in lr["theorems"].items():
            print(f"  {t}: rc={info['lean_rc']} axioms={info['axioms']}")

    mp, vp, mkp, n = promote_manifest(args.prev_count, args.wp_label, [pathlib.Path(x) for x in args.extra])
    print(f"PROMOTED {mp.name} ({n} files)")
    print(f"  manifest: {sha256_file(mp)}")
    print(f"  verifier: {sha256_file(vp)}")
    print(f"  makefile: {sha256_file(mkp)}")

    if args.run_gate:
        r = subprocess.run(["make", "-f", mkp.name, f"verify-all-{n}"], cwd=str(HERE), text=True)
        return r.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
