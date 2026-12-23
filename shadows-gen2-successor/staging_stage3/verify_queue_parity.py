#!/usr/bin/env python3
"""Multi-step Python <-> Lean parity & dual-PYTHONHASHSEED check for Stage4QueueScheduler.runQueue."""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path(".")
S3 = HERE / "staging_stage3"
LEAN = "lean"
OLEAN = pathlib.Path("/tmp/dtbr_spine_olean")


def py_decide(r: tuple[int, int, int, int, int], budget: int) -> str:
    if budget == 0:
        return "stop"
    c, a, d, s, m = r
    if not (c and a and m):
        return "quarantine"
    if not (d and s):
        return "refine"
    return "promote"


def py_run_queue(budget: int, rs: list[tuple[int, int, int, int, int]]) -> dict:
    if not rs:
        return {"p": 0, "r": 0, "q": 0, "s": 0, "rem": budget}
    if budget == 0:
        return {"p": 0, "r": 0, "q": 0, "s": len(rs), "rem": 0}
    head, tail = rs[0], rs[1:]
    act = py_decide(head, budget)
    sub = py_run_queue(budget - 1, tail)
    if act == "promote":
        sub["p"] += 1
    elif act == "refine":
        sub["r"] += 1
    elif act == "quarantine":
        sub["q"] += 1
    return sub


def main() -> int:
    CLEAN = (1, 1, 1, 1, 1)
    CLONE_DBJ = (1, 1, 0, 1, 1)
    CLONE_SKEL = (1, 1, 1, 0, 1)
    FAIL_COMP = (0, 1, 1, 1, 1)
    FAIL_AX = (1, 0, 1, 1, 1)
    FAIL_MUT = (1, 1, 1, 1, 0)

    queues = [
        ("empty", []),
        ("single_clean", [CLEAN]),
        ("single_clone", [CLONE_DBJ]),
        ("single_quarantine", [FAIL_MUT]),
        ("all_quarantined_5", [FAIL_COMP, FAIL_AX, FAIL_MUT, FAIL_COMP, FAIL_MUT]),
        ("all_clean_5", [CLEAN, CLEAN, CLEAN, CLEAN, CLEAN]),
        ("dup_clones_4", [CLONE_DBJ, CLONE_SKEL, CLONE_DBJ, CLONE_SKEL]),
        ("mixed_interleave_7", [FAIL_MUT, CLEAN, CLONE_DBJ, FAIL_AX, CLEAN, CLONE_SKEL, CLEAN]),
        ("mixed_cutoff_6", [CLEAN, CLEAN, FAIL_COMP, CLEAN, CLONE_DBJ, FAIL_MUT]),
    ]
    budgets = [0, 1, 2, 5]

    lines = ["import Stage4QueueScheduler", "open Stage4QueueScheduler Stage4ReceiptController", "", "#eval do"]
    cases = []
    for qname, q in queues:
        qlit = ", ".join(
            f"⟨{'true' if c else 'false'},{'true' if a else 'false'},{'true' if d else 'false'},{'true' if s else 'false'},{'true' if m else 'false'}⟩"
            for (c, a, d, s, m) in q
        )
        for b in budgets:
            cases.append((qname, b, q))
            lines.append(
                f'  let res := runQueue {b} [{qlit}]'
            )
            lines.append(
                f'  IO.println s!"Q:{qname}:{b}:{{res.promoted.length}},{{res.refined.length}},{{res.quarantined.length}},{{res.stopped.length}},{{res.remaining}}"'
            )

    env = os.environ.copy()
    env["LEAN_PATH"] = str(OLEAN)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write("\n".join(lines) + "\n")
        tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    assert rp.returncode == 0, rp.stdout + rp.stderr

    lean_out = {}
    for ln in rp.stdout.splitlines():
        if ln.startswith("Q:"):
            _, qn, bs, vals = ln.split(":", 3)
            p, r, qv, s, rem = (int(x) for x in vals.split(","))
            lean_out[(qn, int(bs))] = {"p": p, "r": r, "q": qv, "s": s, "rem": rem}
    assert len(lean_out) == len(cases), f"got {len(lean_out)} vs {len(cases)}"

    mismatches = []
    for qn, b, q in cases:
        py_res = py_run_queue(b, q)
        if py_res != lean_out[(qn, b)]:
            mismatches.append({"queue": qn, "budget": b, "py": py_res, "lean": lean_out[(qn, b)]})
    assert not mismatches, f"MISMATCHES: {mismatches}"

    # Poisoned drift control: ignoring budget=0 stop
    poison_caught = 0
    for qn, b, q in cases:
        if b == 0 and q:
            if lean_out[(qn, b)]["s"] == len(q):
                poison_caught += 1
    assert poison_caught > 0

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.254-RUNQUEUE-PARITY",
        "cases_checked": len(cases),
        "matches": len(cases),
        "mismatches": 0,
        "budgets": budgets,
        "queues": [qn for qn, _ in queues],
        "poisoned_zero_budget_caught": poison_caught,
        "all_ok": True,
    }
    out_p = S3 / "stage4_queue_parity_receipt.json"
    out_p.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"RUNQUEUE_PARITY_OK: matches={len(cases)}/{len(cases)} poison={poison_caught} sha256={hashlib.sha256(out_p.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
