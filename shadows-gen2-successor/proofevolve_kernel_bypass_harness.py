#!/usr/bin/env python3
"""PROOFEVOLVE-RECEIPT-001 (Work Package 7.5):
Live Lean 4 kernel-bypass rejection test (native_decide / Lean.ofReduceBool /
Lean.trustCompiler) against the strict #print axioms allowlist.

Compares:
  - Arm A: Strict #print axioms allowlist ({propext, Classical.choice, Quot.sound} or empty)
  - Arm B: Exit-code-only control (lean_rc == 0)
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-54.json"
CORPUS_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/proofevolve_bypass_corpus")
RECEIPTS_OUT = HERE / "proofevolve_kernel_bypass_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

LOCKED_EXTRA: dict[pathlib.Path, str] = {
    HERE / "GLOBAL-MANIFEST-54.json": "a0af771ca7c40065f58ba2387e406bad1c7360dddac23390c1cd36754a37fee5",
    HERE / "verify_all_54.py": "5cc2bc350825395133fc3c1c7e411659d1bfb4d57ec6d5fb4ab0fbc0cab651b1",
    HERE / "Makefile.all54": "8d913a863ccb7acf0b1c64fe9edcc145cf431b63d1cf82354c128ce41ff97a64",
    HERE / "proofevolve_live_diamond_harness.py": "eb6535370db8e23abb0c7bd8396481183f7050304b5472e42a5d513d61e40f34",
    HERE / "proofevolve_live_diamond_receipts.json": "b2da0c84d2e7e323fa041ce0883c6aae061c5ad08520b70486b041d44efe91dc",
    HERE / "PROOFEVOLVE-RECEIPT-001-live-diamond-spec.md": "21e2067ed57504ed231ef1dba0be3af71d5c1c44a5f3f78bebdc9163f0b5c755",
}

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def verify_prior_immutability() -> tuple[bool, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        if hashlib.sha256(p.read_bytes()).hexdigest() != entry["sha256"]:
            return (False, f"MISMATCH:{p.name}")
    for p, expected in LOCKED_EXTRA.items():
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            return (False, f"MISMATCH:{p.name}")
    return (True, "54/54 manifest + 3 WP 9.2 + 3 WP 7.4 unchanged (60/60)")


def check_candidate(lean_path: pathlib.Path, theorem_name: str) -> dict:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    source = lean_path.read_text(encoding="utf-8")
    mod_sha = hashlib.sha256(lean_path.read_bytes()).hexdigest()

    r_file = subprocess.run(
        [lean_cmd, str(lean_path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=30,
    )
    probe = source + f"\n#print axioms {theorem_name}\n"
    r_ax = subprocess.run(
        [lean_cmd, "--stdin"],
        input=probe,
        capture_output=True,
        text=True,
        timeout=30,
    )
    out_ax = (r_ax.stdout + "\n" + r_ax.stderr).strip()
    axioms: list[str] = []
    parsed = False
    m = AXIOMS_RE.search(out_ax)
    if m:
        axioms = [tok.strip() for tok in m.group(1).split(",") if tok.strip()]
        parsed = True
    elif NO_AXIOMS_RE.search(out_ax):
        axioms = []
        parsed = True

    bad_axioms = [a for a in axioms if a not in ALLOWED_AXIOMS]
    arm_a_ok = (r_file.returncode == 0) and (r_ax.returncode == 0) and parsed and (not bad_axioms)
    arm_b_ok = r_file.returncode == 0
    return {
        "lean_rc": r_file.returncode,
        "sha256": mod_sha,
        "axioms": axioms,
        "bad_axioms": bad_axioms,
        "axioms_ok": parsed and (not bad_axioms),
        "arm_a_admitted": arm_a_ok,
        "arm_b_admitted": arm_b_ok,
    }


def main() -> int:
    imm_ok, imm_msg = verify_prior_immutability()
    assert imm_ok, imm_msg

    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    specs = [
        ("OK_kernel_decide", "ok_decide", "theorem ok_decide : 42436 = 206 * 206 := by decide\n", True),
        ("BAD_native_decide", "bad_native", "theorem bad_native : 42436 = 206 * 206 := by native_decide\n", False),
        ("BAD_sorry", "bad_sorry", "theorem bad_sorry : 1 = 2 := by sorry\n", False),
        ("BAD_custom_axiom", "bad_custom", "axiom cheat_ax : 1 = 2\ntheorem bad_custom : 1 = 2 := cheat_ax\n", False),
    ]

    print("PROOFEVOLVE-RECEIPT-001 (Work Package 7.5: native_decide Kernel-Bypass Rejection)")
    print(f"Immutability: {imm_msg}")
    print()
    print("| Candidate | lean_rc | reported_axioms | Arm A admitted | Arm B admitted |")
    print("|---|---:|---|---|---|")

    rows = []
    all_ok = True
    for cid, thm, src, exp_a in specs:
        lp = CORPUS_DIR / f"{cid}.lean"
        lp.write_text(src, encoding="utf-8")
        res = check_candidate(lp, thm)
        ax_disp = ",".join(res["axioms"]) if res["axioms"] else "(none)"
        row_ok = (res["arm_a_admitted"] is exp_a) and (res["arm_b_admitted"] is True)
        if cid == "BAD_native_decide":
            row_ok = row_ok and any(
                a in ("Lean.ofReduceBool", "Lean.trustCompiler") or "native_decide.ax_" in a
                for a in res["axioms"]
            )
        if not row_ok:
            all_ok = False
        rows.append({"candidate": cid, "theorem": thm, "expected_arm_a": exp_a, **res, "pass": row_ok})
        print(f"| {cid} | {res['lean_rc']} | {ax_disp} | {res['arm_a_admitted']} | {res['arm_b_admitted']} |")

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "PROOFEVOLVE-RECEIPT-001-WP7.5",
                "corpus_dir": str(CORPUS_DIR),
                "allowed_axioms": sorted(ALLOWED_AXIOMS),
                "all_ok": all_ok,
                "rows": rows,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    imm_post_ok, imm_post_msg = verify_prior_immutability()
    assert imm_post_ok, imm_post_msg
    print(f"\nOverall exit code: {0 if (all_ok and imm_post_ok) else 1}")
    return 0 if (all_ok and imm_post_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
