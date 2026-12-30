#!/usr/bin/env python3
"""Automated verification checker for /workspace/research/subspace-bridge.

Enforces:
1. All Lean modules compile cleanly with zero errors.
2. Zero 'sorry', zero custom 'axiom', zero 'native_decide' in all .lean files.
3. Every proved/created/separating link in bridge_links.json names real theorems
   that exist in the compiled Lean source files.
4. '#print axioms' audit on every public theorem uses ONLY standard Lean axioms
   {propext, Classical.choice, Quot.sound}.
"""
from __future__ import annotations
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILES = [
    ("SubspaceBridge/Core.lean", "SubspaceBridge.Core"),
    ("SubspaceBridge/Tightenings.lean", "SubspaceBridge.Tightenings"),
    ("SubspaceBridge/DTBRBridge.lean", "SubspaceBridge.DTBRBridge"),
    ("SubspaceBridge/Expansions.lean", "SubspaceBridge.Expansions"),
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRES_THEOREMS = {
    "Proved bridge",
    "Created bridge",
    "Analogy with proved separating fact",
}


def check_forbidden_tokens() -> None:
    for rel, _ in LEAN_FILES + [("SubspaceBridge.lean", "")]:
        text = (ROOT / rel).read_text(encoding="utf-8")
        # Strip line comments and block comments for token check
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
        no_line = re.sub(r"--.*", "", no_block)
        for bad in ("sorry", "native_decide", "admit"):
            if re.search(rf"\b{bad}\b", no_line):
                sys.exit(f"FAIL: forbidden token '{bad}' found in {rel}")
        if re.search(r"^\s*axiom\b", no_line, flags=re.M):
            sys.exit(f"FAIL: custom 'axiom' declaration found in {rel}")
    print("[ok] zero sorry / native_decide / admit / custom axiom")


def collect_theorems() -> set[str]:
    found: set[str] = set()
    for rel, ns in LEAN_FILES:
        text = (ROOT / rel).read_text(encoding="utf-8")
        for m in re.finditer(r"^theorem\s+([A-Za-z0-9_']+)", text, flags=re.M):
            found.add(f"{ns}.{m.group(1)}")
    print(f"[ok] found {len(found)} public theorems across {len(LEAN_FILES)} modules")
    return found


def check_links(theorems: set[str]) -> None:
    data = json.loads((ROOT / "bridge_links.json").read_text(encoding="utf-8"))
    links = data["links"]
    missing = []
    empty_proved = []
    for link in links:
        label = link["label"]
        cited = link["theorems"]
        if label in REQUIRES_THEOREMS and not cited:
            empty_proved.append(link["id"])
        for thm in cited:
            if thm not in theorems:
                missing.append((link["id"], thm))
    if empty_proved:
        sys.exit(f"FAIL: proved/created links with no theorems: {empty_proved}")
    if missing:
        sys.exit(f"FAIL: links citing unknown theorems: {missing}")
    print(f"[ok] all {len(links)} links in bridge_links.json verified against real theorems")


def run_compile() -> None:
    res = subprocess.run([str(ROOT / "compile.sh")], capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        sys.exit(f"FAIL: compile.sh exited with {res.returncode}")
    print("[ok] compile.sh succeeded (all modules built cleanly)")


def check_axioms(theorems: set[str]) -> None:
    env = os.environ.copy()
    env["PATH"] = f"{os.path.expanduser('~')}/.elan/bin:{env.get('PATH', '')}"
    gln = os.environ.get("GLN_REPO", "/workspace/gln-verify/repo")
    base_lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=gln, capture_output=True, text=True, check=True).stdout.strip()
    env["LEAN_PATH"] = f"{ROOT}/oleans:{base_lp}"
    res = subprocess.run(
        ["lean", "-R", str(ROOT), str(ROOT / "AuditAxioms.lean")],
        cwd=os.environ.get("GLN_REPO", "/workspace/gln-verify/repo"),
        env=env,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        sys.exit(f"FAIL: AuditAxioms.lean failed with {res.returncode}")
    audited = set()
    bad = []
    for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", res.stdout):
        name, ax_str = m.group(1), m.group(2).strip()
        audited.add(name)
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        disallowed = axs - ALLOWED_AXIOMS
        if disallowed:
            bad.append((name, sorted(disallowed)))
    for m2 in re.finditer(r"'([^']+)' does not depend on any axioms", res.stdout):
        audited.add(m2.group(1))
    if bad:
        sys.exit(f"FAIL: non-standard axioms detected: {bad}")
    unaudited = theorems - audited
    if unaudited:
        sys.exit(f"FAIL: theorems missing from AuditAxioms.lean: {sorted(unaudited)}")
    print(f"[ok] #print axioms verified all {len(audited)} public theorems (standard axioms only: {sorted(ALLOWED_AXIOMS)})")


def main() -> None:
    check_forbidden_tokens()
    theorems = collect_theorems()
    check_links(theorems)
    run_compile()
    check_axioms(theorems)
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
