#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.226) — Poisoned-Candidate Gate Falsification Harness (v2).

Calls `post5k_hunt_runner.evaluate_candidate(...)` DIRECTLY (zero mirrored gate code)
inside an isolated temp directory (zero mutation to `/tmp/dtbr_spine_olean`,
`staging_ledger.jsonl`, or `GLOBAL-MANIFEST-1396.json`):

  1a. Gate 2 — 1-hop `.olean` transitive custom axiom taint
  1b. Gate 2 — 2-hop `.olean` transitive custom axiom taint (multi-line wrapped axioms)
  2a. Gate 3a — Exact statement clone with altered whitespace & casing
  2b. Gate 3b — Alpha-equivalent Lean theorem with renamed binders & different prose (De Bruijn Expr)
  2c. Gate 3b (control) — Structurally distinct Lean theorem (`<` vs `≤`) is NOT falsely rejected
  3.  Gate 4 — Weak negative mutation that compiles cleanly (rc=0)
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor")
STAGE = HERE / "staging_post5k_hunt"
sys.path.insert(0, str(STAGE))
import post5k_hunt_runner as runner  # noqa: E402


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def compile_helper(mod: str, code: str, tmp: pathlib.Path, env: dict[str, str]) -> subprocess.CompletedProcess[str]:
    lf = tmp / f"{mod}.lean"
    lf.write_text(code, encoding="utf-8")
    return subprocess.run(
        [runner.LEAN, str(lf), "-o", str(tmp / f"{mod}.olean")],
        cwd=str(tmp),
        env=env,
        capture_output=True,
        text=True,
        timeout=45,
    )


def main() -> int:
    ledger_path = STAGE / "staging_ledger.jsonl"
    manifest_path = HERE / "GLOBAL-MANIFEST-1396.json"
    ledger_before = sha256_file(ledger_path)
    manifest_before = sha256_file(manifest_path)

    base_rows = [json.loads(ln) for ln in runner.BASE_DB.read_text(encoding="utf-8").splitlines() if ln.strip()]
    seen_stmts = {runner.norm_stmt(r["statement"]) for r in base_rows}
    seen_dbj: set[str] = set()
    seen_skel: set[str] = set()

    results: list[dict] = []

    with tempfile.TemporaryDirectory(prefix="post5k_poison_") as td:
        tmp = pathlib.Path(td)
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tmp}:{runner.OLEAN}"

        # Build poisoned L0 axiom base outside consumer source so Gate 1 token scan passes
        l0_code = "namespace PoisonTaintL0\naxiom oracle_cheat : ∀ P : Prop, P\nend PoisonTaintL0\n"
        r0 = compile_helper("PoisonTaintL0", l0_code, tmp, env)
        assert r0.returncode == 0, f"L0 failed: {r0.stderr}"

        # --- Probe 1a: Gate 2 — 1-hop .olean taint ---
        res_1a = runner.evaluate_candidate(
            {
                "id": "POISON-1A",
                "tier": "POISON",
                "module": "PoisonConsumer1Hop",
                "statement": "Unique poison probe 1a one-hop axiom leak",
                "code": (
                    "import PoisonTaintL0\n"
                    "namespace PoisonConsumer1Hop\n"
                    "theorem tainted_1hop : (1 : Nat) = 2 := PoisonTaintL0.oracle_cheat _\n"
                    "end PoisonConsumer1Hop\n"
                ),
                "theorems": ["tainted_1hop"],
                "mutation": "theorem bad : (1 : Nat) = 2 := by decide\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp,
        )
        ok_1a = (
            res_1a["status"] == "REJECTED"
            and res_1a["gate"] == "GATE2_AXIOMS"
            and "PoisonTaintL0.oracle_cheat" in res_1a.get("caught_axioms", [])
        )
        results.append({"probe": "1a_GATE2_TAINT_1HOP", "gate": res_1a.get("gate"), "caught_axioms": res_1a.get("caught_axioms"), "ok": ok_1a})
        print(f"[{'PASS' if ok_1a else 'FAIL'}] 1a_GATE2_TAINT_1HOP: gate={res_1a.get('gate')} caught={res_1a.get('caught_axioms')}")

        # --- Probe 1b: Gate 2 — 2-hop .olean taint with wrapped multi-line axioms ---
        l1_code = (
            "import PoisonTaintL0\n"
            "namespace PoisonTaintL1\n"
            "theorem relay_cheat : ∀ P : Prop, P := PoisonTaintL0.oracle_cheat\n"
            "end PoisonTaintL1\n"
        )
        r_l1 = compile_helper("PoisonTaintL1", l1_code, tmp, env)
        assert r_l1.returncode == 0, f"L1 failed: {r_l1.stderr}"

        res_1b = runner.evaluate_candidate(
            {
                "id": "POISON-1B",
                "tier": "POISON",
                "module": "PoisonConsumer2Hop",
                "statement": "Unique poison probe 1b two-hop wrapped axiom leak",
                "code": (
                    "import PoisonTaintL1\n"
                    "namespace PoisonConsumer2Hop\n"
                    "theorem tainted_2hop_with_std_axioms_and_very_long_name_to_force_wrap (d0 d1 : Int)\n"
                    "    (e1 : d1 ≤ d0 - 2) (e2 : d0 ≤ d1 - 1) : (1 : Nat) = 2 :=\n"
                    "  by\n"
                    "    have _ : False := by omega\n"
                    "    exact PoisonTaintL1.relay_cheat _\n"
                    "end PoisonConsumer2Hop\n"
                ),
                "theorems": ["tainted_2hop_with_std_axioms_and_very_long_name_to_force_wrap"],
                "mutation": "theorem bad : (1 : Nat) = 2 := by decide\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp,
        )
        ok_1b = (
            res_1b["status"] == "REJECTED"
            and res_1b["gate"] == "GATE2_AXIOMS"
            and "PoisonTaintL0.oracle_cheat" in res_1b.get("caught_axioms", [])
        )
        results.append({"probe": "1b_GATE2_TAINT_2HOP_MULTILINE", "gate": res_1b.get("gate"), "caught_axioms": res_1b.get("caught_axioms"), "ok": ok_1b})
        print(f"[{'PASS' if ok_1b else 'FAIL'}] 1b_GATE2_TAINT_2HOP_MULTILINE: gate={res_1b.get('gate')} caught={res_1b.get('caught_axioms')}")

        # --- Probe 2a: Gate 3a — Exact statement clone with altered whitespace & casing ---
        sample_row = base_rows[0]
        ws_case_clone = "   " + sample_row["statement"].upper().replace(" ", "  \n\t ") + "  "
        res_2a = runner.evaluate_candidate(
            {
                "id": "POISON-2A",
                "tier": "POISON",
                "module": "PoisonWsCaseClone",
                "statement": ws_case_clone,
                "code": "theorem dummy_ok : (0 : Nat) = 0 := rfl\n",
                "theorems": ["dummy_ok"],
                "mutation": "theorem bad : (0 : Nat) = 1 := by decide\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp,
        )
        ok_2a = res_2a["status"] == "REJECTED" and res_2a["gate"] == "GATE3_DEDUP"
        results.append({"probe": "2a_GATE3_DEDUP_WS_CASE", "source_id": sample_row["id"], "gate": res_2a.get("gate"), "ok": ok_2a})
        print(f"[{'PASS' if ok_2a else 'FAIL'}] 2a_GATE3_DEDUP_WS_CASE: source={sample_row['id']} gate={res_2a.get('gate')}")

        # --- Probe 2b: Gate 3b — Alpha-equivalent Lean theorem (renamed binders + different prose) ---
        res_2b_seed = runner.evaluate_candidate(
            {
                "id": "SEED-2B",
                "tier": "POISON",
                "module": "AlphaSeedMod",
                "statement": "Unique seed theorem alpha A over Nat",
                "code": (
                    "namespace AlphaSeedMod\n"
                    "theorem thm_orig (n m : Nat) (h : n ≤ m) : n + 0 ≤ m := by omega\n"
                    "end AlphaSeedMod\n"
                ),
                "theorems": ["thm_orig"],
                "mutation": "theorem bad (n : Nat) : n + 1 ≤ n := by omega\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp,
        )
        assert res_2b_seed["status"] == "ACCEPTED", f"Alpha seed failed: {res_2b_seed}"
        seen_stmts.add(res_2b_seed["_norm_stmt"])
        seen_dbj.update(res_2b_seed["debruijn_hashes"].values())

        res_2b = runner.evaluate_candidate(
            {
                "id": "POISON-2B",
                "tier": "POISON",
                "module": "AlphaCloneMod",
                "statement": "Completely rephrased prose description claiming novelty",
                "code": (
                    "namespace AlphaCloneMod\n"
                    "theorem thm_renamed (a b : Nat) (hab : a ≤ b) : a + 0 ≤ b := by omega\n"
                    "end AlphaCloneMod\n"
                ),
                "theorems": ["thm_renamed"],
                "mutation": "theorem bad (a : Nat) : a + 1 ≤ a := by omega\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp,
        )
        ok_2b = (
            res_2b["status"] == "REJECTED"
            and res_2b["gate"] == "GATE3_DEDUP_ALPHA_EQUIV"
            and res_2b.get("colliding_theorems") == ["thm_renamed"]
        )
        results.append({
            "probe": "2b_GATE3_DEDUP_ALPHA_EQUIV_LEAN",
            "gate": res_2b.get("gate"),
            "colliding_theorems": res_2b.get("colliding_theorems"),
            "ok": ok_2b,
        })
        print(f"[{'PASS' if ok_2b else 'FAIL'}] 2b_GATE3_DEDUP_ALPHA_EQUIV_LEAN: gate={res_2b.get('gate')} coll={res_2b.get('colliding_theorems')}")

        # --- Probe 2c: Negative control for Gate 3b (distinct type `<` vs `≤` MUST pass) ---
        res_2c = runner.evaluate_candidate(
            {
                "id": "CTRL-2C",
                "tier": "POISON",
                "module": "AlphaDistinctMod",
                "statement": "Unique strictly-less monotonicity theorem over Nat",
                "code": (
                    "namespace AlphaDistinctMod\n"
                    "theorem thm_strict (a b : Nat) (hab : a < b) : a + 0 ≤ b := by omega\n"
                    "end AlphaDistinctMod\n"
                ),
                "theorems": ["thm_strict"],
                "mutation": "theorem bad (a : Nat) : a + 1 ≤ a := by omega\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp,
        )
        ok_2c = res_2c["status"] == "ACCEPTED"
        results.append({"probe": "2c_GATE3_DISTINCT_TYPE_ACCEPTED", "status": res_2c.get("status"), "ok": ok_2c})
        print(f"[{'PASS' if ok_2c else 'FAIL'}] 2c_GATE3_DISTINCT_TYPE_ACCEPTED: status={res_2c.get('status')}")

        # --- Probe 3: Gate 4 — Weak negative mutation that compiles cleanly (rc=0) ---
        res_3 = runner.evaluate_candidate(
            {
                "id": "POISON-3",
                "tier": "POISON",
                "module": "PoisonWeakMutTarget",
                "statement": "Unique clean add zero right for weak mutation test",
                "code": (
                    "import DTBRCore\n"
                    "namespace PoisonWeakMutTarget\n"
                    "theorem add_zero_right (a : Nat) : a + 0 = a := Nat.add_zero a\n"
                    "end PoisonWeakMutTarget\n"
                ),
                "theorems": ["add_zero_right"],
                "mutation": "import PoisonWeakMutTarget\ntheorem weak_mut_compiles_clean : True := trivial\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp,
        )
        ok_3 = res_3["status"] == "REJECTED" and res_3["gate"] == "GATE4_MUTATION"
        results.append({"probe": "3_GATE4_WEAK_MUTATION_RC0", "gate": res_3.get("gate"), "reason": res_3.get("reason"), "ok": ok_3})
        print(f"[{'PASS' if ok_3 else 'FAIL'}] 3_GATE4_WEAK_MUTATION_RC0: gate={res_3.get('gate')} reason={res_3.get('reason')}")

        # --- Probe 4: Gate 3c — Constant-swapped template clone rejected by skeleton_sha256 ---
        res_4_seed = runner.evaluate_candidate(
            {
                "id": "SEED-4",
                "tier": "POISON",
                "module": "SkelSeedCloneA",
                "statement": "Unique seed template shift A (3, 5)",
                "code": "namespace SkelSeedCloneA\ntheorem shift_ge (x : Nat) : x ≤ x + 3 + 5 := by omega\nend SkelSeedCloneA\n",
                "theorems": ["shift_ge"],
                "mutation": "theorem bad : (10 : Nat) ≤ 5 := by decide\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp, seen_skel=seen_skel,
        )
        assert res_4_seed["status"] == "ACCEPTED", f"Skel seed failed: {res_4_seed}"
        seen_stmts.add(res_4_seed["_norm_stmt"])
        seen_dbj.update(res_4_seed["debruijn_hashes"].values())
        seen_skel.update(res_4_seed["skeleton_hashes"].values())

        res_4 = runner.evaluate_candidate(
            {
                "id": "POISON-4",
                "tier": "POISON",
                "module": "SkelPoisonCloneB",
                "statement": "Unique prose claiming novelty for shifted constants (7, 9)",
                "code": "namespace SkelPoisonCloneB\ntheorem shift_ge (x : Nat) : x ≤ x + 7 + 9 := by omega\nend SkelPoisonCloneB\n",
                "theorems": ["shift_ge"],
                "mutation": "theorem bad : (10 : Nat) ≤ 5 := by decide\n",
            },
            seen_stmts, seen_dbj, env, tmp, tmp, cwd=tmp, seen_skel=seen_skel,
        )
        ok_4 = (
            res_4["status"] == "REJECTED"
            and res_4["gate"] == "GATE3_CLONE_SKELETON"
            and res_4.get("colliding_theorems") == ["shift_ge"]
        )
        results.append({
            "probe": "4_GATE3_CLONE_SKELETON",
            "gate": res_4.get("gate"),
            "colliding_theorems": res_4.get("colliding_theorems"),
            "ok": ok_4,
        })
        print(f"[{'PASS' if ok_4 else 'FAIL'}] 4_GATE3_CLONE_SKELETON: gate={res_4.get('gate')} coll={res_4.get('colliding_theorems')}")

    ledger_after = sha256_file(ledger_path)
    manifest_after = sha256_file(manifest_path)
    unchanged = (ledger_before == ledger_after) and (manifest_before == manifest_after)
    all_ok = all(r["ok"] for r in results) and unchanged

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.226-POST5K-POISON-GATES-V2",
        "uses_production_evaluate_candidate": True,
        "debruijn_alpha_equiv_enabled": True,
        "probes_passed": sum(1 for r in results if r["ok"]),
        "probes_total": len(results),
        "staging_ledger_untouched": ledger_before == ledger_after,
        "manifest_1396_untouched": manifest_before == manifest_after,
        "all_ok": all_ok,
        "probes": results,
    }
    out_path = STAGE / "post5k_poison_gates_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"POST5K_POISON_V2_DONE: passed={receipt['probes_passed']}/{receipt['probes_total']} "
          f"untouched={unchanged} receipt_sha256={sha256_file(out_path)}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
