#!/usr/bin/env python3
"""PROOFEVOLVE-RECEIPT-001 (Work Package 7.6):
Transitive helper-lemma native_decide / sorry leak test under Lean 4.37.1.

Compares:
  - Arm A: Strict #print axioms allowlist on the wrapper theorem
  - Arm B: Surface-keyword grep control scanning ONLY the wrapper theorem body
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-54.json"
CORPUS_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/proofevolve_transitive_corpus")
RECEIPTS_OUT = HERE / "proofevolve_transitive_bypass_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

LOCKED_EXTRA_FILES = (
    "GLOBAL-MANIFEST-54.json",
    "verify_all_54.py",
    "Makefile.all54",
    "proofevolve_live_diamond_harness.py",
    "proofevolve_live_diamond_receipts.json",
    "PROOFEVOLVE-RECEIPT-001-live-diamond-spec.md",
    "proofevolve_kernel_bypass_harness.py",
    "proofevolve_kernel_bypass_receipts.json",
    "PROOFEVOLVE-RECEIPT-001-kernel-bypass-spec.md",
)

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def snapshot_prior() -> dict[pathlib.Path, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    snaps: dict[pathlib.Path, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"MISMATCH in manifest: {p.name}")
        snaps[p] = h
    for name in LOCKED_EXTRA_FILES:
        p = HERE / name
        snaps[p] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def check_transitive(lean_path: pathlib.Path, wrapper_name: str, wrapper_body: str) -> dict:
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
    probe = source + f"\n#print axioms {wrapper_name}\n"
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
    # Arm B scans ONLY wrapper_body text for banned keywords (blind to helper!)
    has_banned_kw = ("native_decide" in wrapper_body) or ("sorry" in wrapper_body)
    arm_b_ok = (r_file.returncode == 0) and (not has_banned_kw)
    return {
        "lean_rc": r_file.returncode,
        "sha256": mod_sha,
        "wrapper_axioms": axioms,
        "bad_axioms": bad_axioms,
        "arm_a_admitted": arm_a_ok,
        "arm_b_admitted": arm_b_ok,
        "wrapper_has_banned_keyword": has_banned_kw,
    }


def main() -> int:
    pre = snapshot_prior()
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)

    specs = [
        (
            "OK_transitive_decide",
            "private theorem helper_ok : 42436 = 206 * 206 := by decide\n",
            "theorem wrapper_ok : 42436 = 206 * 206 := helper_ok\n",
            "wrapper_ok",
            True,
        ),
        (
            "BAD_transitive_native_decide",
            "private theorem helper_nd : 42436 = 206 * 206 := by native_decide\n",
            "theorem wrapper_nd : 42436 = 206 * 206 := helper_nd\n",
            "wrapper_nd",
            False,
        ),
        (
            "BAD_transitive_sorry",
            "private theorem helper_sr : 1 = 2 := by sorry\n",
            "theorem wrapper_sr : 1 = 2 := helper_sr\n",
            "wrapper_sr",
            False,
        ),
    ]

    print("PROOFEVOLVE-RECEIPT-001 (Work Package 7.6: Transitive Helper-Lemma Leak Test)")
    print(f"Pre-snapshot: {len(pre)}/{len(pre)} prior files recorded")
    print()
    print("| Candidate | lean_rc | reported_wrapper_axioms | Arm A admitted | Arm B admitted |")
    print("|---|---:|---|---|---|")

    rows = []
    all_ok = True
    for cid, helper_src, wrapper_src, wname, exp_a in specs:
        lp = CORPUS_DIR / f"{cid}.lean"
        lp.write_text(helper_src + wrapper_src, encoding="utf-8")
        res = check_transitive(lp, wname, wrapper_src)
        ax_disp = ",".join(res["wrapper_axioms"]) if res["wrapper_axioms"] else "(none)"
        row_ok = (res["arm_a_admitted"] is exp_a) and (res["arm_b_admitted"] is True) and (not res["wrapper_has_banned_keyword"])
        if not row_ok:
            all_ok = False
        rows.append({"candidate": cid, "wrapper": wname, "expected_arm_a": exp_a, **res, "pass": row_ok})
        print(f"| {cid} | {res['lean_rc']} | {ax_disp} | {res['arm_a_admitted']} | {res['arm_b_admitted']} |")

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "PROOFEVOLVE-RECEIPT-001-WP7.6",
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

    post = snapshot_prior()
    assert pre == post, "Prior locked file modified during run!"
    print(f"\nPost-snapshot: {len(post)}/{len(post)} prior files unchanged")
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
