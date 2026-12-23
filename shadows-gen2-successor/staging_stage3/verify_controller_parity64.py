#!/usr/bin/env python3
"""Exhaustive 64-case parity check: Python receipt routing <-> Stage4ReceiptController.decideNext.

Tests all 2^5 = 32 Receipt bitmasks (compileOk, axiomsOk, dbjNovel, skelNovel, mutRejected)
x budget in {0, 1} directly against Lean 4.37.1 kernel `#eval` output.
Also runs a 1-bit poisoned Python drift negative control confirming mismatch detection.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(".")
S3 = HERE / "staging_stage3"
LEAN = "lean"
OLEAN = pathlib.Path("/tmp/dtbr_spine_olean")


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def python_decide_next(
    compile_ok: bool,
    axioms_ok: bool,
    dbj_novel: bool,
    skel_novel: bool,
    mut_rejected: bool,
    budget: int,
) -> str:
    """Mirror of `post5k_hunt_runner.evaluate_candidate` routing decision."""
    if budget == 0:
        return "stop"
    if not (compile_ok and axioms_ok and mut_rejected):
        return "quarantine"
    if not (dbj_novel and skel_novel):
        return "refine"
    return "promote"


def query_lean_all_64(env: dict[str, str]) -> dict[tuple[bool, bool, bool, bool, bool, int], str]:
    lines = ["import Stage4ReceiptController", "open Stage4ReceiptController", ""]
    lines.append("def actStr : Action → String")
    lines.append('  | .promote => "promote"')
    lines.append('  | .refine => "refine"')
    lines.append('  | .quarantine => "quarantine"')
    lines.append('  | .stop => "stop"')
    lines.append("")
    lines.append("#eval do")
    for c, a, d, s, m in itertools.product([False, True], repeat=5):
        cb, ab, db, sb, mb = ("true" if x else "false" for x in (c, a, d, s, m))
        for b in (0, 1):
            lines.append(
                f'  IO.println s!"P:{int(c)},{int(a)},{int(d)},{int(s)},{int(m)},{b}:{{actStr (decideNext ⟨{cb},{ab},{db},{sb},{mb}⟩ {b})}}"'
            )
    src = "\n".join(lines) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src); tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    if rp.returncode != 0:
        raise RuntimeError(f"Lean 64-case eval failed: {(rp.stdout + rp.stderr)[:500]}")
    out = {}
    for ln in rp.stdout.splitlines():
        if ln.startswith("P:"):
            _, key, val = ln.split(":", 2)
            parts = [int(x) for x in key.split(",")]
            tup = (bool(parts[0]), bool(parts[1]), bool(parts[2]), bool(parts[3]), bool(parts[4]), parts[5])
            out[tup] = val.strip()
    assert len(out) == 64, f"expected 64 rows from Lean, got {len(out)}"
    return out


def main() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = str(OLEAN)
    lean_map = query_lean_all_64(env)

    counts = {"promote": 0, "refine": 0, "quarantine": 0, "stop": 0}
    mismatches = []
    for k, lean_act in sorted(lean_map.items()):
        py_act = python_decide_next(*k)
        counts[lean_act] += 1
        if py_act != lean_act:
            mismatches.append({"case": list(k), "lean": lean_act, "python": py_act})
    assert not mismatches, f"PARITY MISMATCHES: {mismatches}"

    # Poisoned negative control: 1-bit drift ignoring mut_rejected
    def poisoned_decide(c, a, d, s, m, b):
        return python_decide_next(c, a, d, s, True, b)

    poison_caught = sum(1 for k, la in lean_map.items() if poisoned_decide(*k) != la)
    assert poison_caught > 0, "poisoned drift was not detected!"

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.249-CONTROLLER-PARITY-64",
        "cases_checked": 64,
        "matches": 64 - len(mismatches),
        "mismatches": len(mismatches),
        "action_distribution": counts,
        "poisoned_drift_caught_cases": poison_caught,
        "all_ok": True,
    }
    out_p = S3 / "stage4_controller_parity64_receipt.json"
    out_p.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"CONTROLLER_PARITY64_OK: matches=64/64 dist={counts} "
        f"poison_caught={poison_caught} sha256={sha256_file(out_p)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
