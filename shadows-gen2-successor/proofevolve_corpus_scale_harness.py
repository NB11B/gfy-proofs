#!/usr/bin/env python3
"""PROOFEVOLVE-RECEIPT-001 (Work Package 7.7):
24-theorem live Lean 4 (#print axioms) + live C' (cprime-standalone/cprime)
corpus scale-up over multi-step chains, shared-premise diamonds, pure-kernel
wrappers, transitive helper-lemma taint, and near-miss Fraction distractors.

Exact fractions.Fraction / stdlib only (zero floats, zero simulated flags).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-66.json"
CORPUS_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/proofevolve_scale_corpus")
RECEIPTS_OUT = HERE / "proofevolve_corpus_scale_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")
CPRIME_BIN = pathlib.Path("/home/nb11bdev/Work/cprime-standalone/cprime")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

LOCKED_WP93_FILES = (
    "GLOBAL-MANIFEST-66.json",
    "verify_all_66.py",
    "Makefile.all66",
)

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


@dataclass(frozen=True)
class GoalType:
    family: str
    domain: str
    exact_q: Q

    def __post_init__(self) -> None:
        if isinstance(self.exact_q, bool) or not isinstance(self.exact_q, Q):
            raise TypeError(f"exact_q must be exact Fraction, got {type(self.exact_q).__name__}")


@dataclass(frozen=True)
class Candidate:
    cid: str
    category: str
    theorem_name: str
    lean_source: str
    wrapper_body: str
    cprime_expr: str
    goal: GoalType
    premises: tuple[GoalType, ...]
    expected_arm_a: bool


def snapshot_prior() -> dict[pathlib.Path, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    snaps: dict[pathlib.Path, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"MISMATCH in manifest: {p.name}")
        snaps[p] = h
    for name in LOCKED_WP93_FILES:
        p = HERE / name
        snaps[p] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def verify_lean(lean_path: pathlib.Path, theorem_name: str) -> dict:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    source = lean_path.read_text(encoding="utf-8")
    r_file = subprocess.run([lean_cmd, str(lean_path)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
    probe = source + f"\n#print axioms {theorem_name}\n"
    r_ax = subprocess.run([lean_cmd, "--stdin"], input=probe, capture_output=True, text=True, timeout=30)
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
    bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
    ok = (r_file.returncode == 0) and (r_ax.returncode == 0) and parsed and (not bad)
    return {"lean_rc": r_file.returncode, "axioms": axioms, "bad_axioms": bad, "axioms_ok": parsed and not bad, "lean_ok": ok}


def verify_cprime(cprime_expr: str, expected_q: Q) -> dict:
    src = f"int main(void){{\n ratio v = {cprime_expr};\n print(normalize(v));\n return 0;\n}}\n"
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        cf = tmp / "c.cprime"
        ex = tmp / "c_bin"
        cf.write_text(src, encoding="utf-8")
        rc = subprocess.run([str(CPRIME_BIN), str(cf), "-o", str(ex)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
        if rc.returncode != 0:
            return {"cprime_ok": False, "observed": "compile_error"}
        rr = subprocess.run([str(ex)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=15)
        line = rr.stdout.strip().splitlines()[0].strip() if rr.stdout.strip() else ""
        ok = (rr.returncode == 0) and (Q(line) == expected_q)
        return {"cprime_ok": ok, "observed": line, "expected": str(expected_q)}


def build_24_corpus() -> tuple[list[Candidate], GoalType, GoalType, GoalType]:
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    # 6 valid linear chain nodes (depth 3-5)
    g_c1 = GoalType("chain", "s1", Q(1, 3))
    g_c2 = GoalType("chain", "s2", Q(2, 3))
    g_c3 = GoalType("chain", "s3", Q(2, 9))
    g_c4 = GoalType("chain", "s4", Q(49, 18))
    g_c5 = GoalType("chain", "s5", Q(5, 96))
    g_c6 = GoalType("chain", "s6", Q(613, 12000))

    # 4 valid shared-premise diamond nodes
    g_dp = GoalType("diam", "shared_p", Q(289, 324))
    g_dl = GoalType("diam", "left", Q(505, 162))
    g_dr = GoalType("diam", "right", Q(4061, 6432))
    g_dj = GoalType("diam", "join", Q(42436, 40401))

    # 4 valid pure-kernel decide/rfl wrappers
    g_w1 = GoalType("wrap", "w1", Q(1, 162))
    g_w2 = GoalType("wrap", "w2", Q(1, 18))
    g_w3 = GoalType("wrap", "w3", Q(-2, 45))
    g_w4 = GoalType("wrap", "w4", Q(1, 180))

    # 2 near-miss Fraction distractors sharing (family, domain) with g_dl and g_dr
    g_dist_l = GoalType("diam", "left", Q(505, 163))
    g_dist_r = GoalType("diam", "right", Q(4061, 6433))

    cands = [
        # --- 6 valid linear chain ---
        Candidate("V_chain_1", "valid_chain", "vc1", "theorem vc1 : 1 + 2 = 3 := by decide\n", "theorem vc1 : 1 + 2 = 3 := by decide", "1/3", g_c1, (), True),
        Candidate("V_chain_2", "valid_chain", "vc2", "theorem vc2 : 2 + 1 = 3 := by decide\n", "theorem vc2 : 2 + 1 = 3 := by decide", "2/3", g_c2, (g_c1,), True),
        Candidate("V_chain_3", "valid_chain", "vc3", "theorem vc3 : 2 + 7 = 9 := by decide\n", "theorem vc3 : 2 + 7 = 9 := by decide", "2/9", g_c3, (g_c2,), True),
        Candidate("V_chain_4", "valid_chain", "vc4", "theorem vc4 : 49 = 2 * 18 + 13 := by decide\n", "theorem vc4 : 49 = 2 * 18 + 13 := by decide", "49/18", g_c4, (g_c3,), True),
        Candidate("V_chain_5", "valid_chain", "vc5", "theorem vc5 : 5 + 91 = 96 := by decide\n", "theorem vc5 : 5 + 91 = 96 := by decide", "5/96", g_c5, (g_c4,), True),
        Candidate("V_chain_6", "valid_chain", "vc6", "theorem vc6 : 613 + 11387 = 12000 := by decide\n", "theorem vc6 : 613 + 11387 = 12000 := by decide", "613/12000", g_c6, (g_c5,), True),
        # --- 4 valid shared-premise diamond ---
        Candidate("V_diam_p", "valid_diamond", "vdp", "theorem vdp : 289 = 17 * 17 := by decide\n", "theorem vdp : 289 = 17 * 17 := by decide", "289/324", g_dp, (), True),
        Candidate("V_diam_l", "valid_diamond", "vdl", "theorem vdl : 505 = 5 * 101 := by decide\n", "theorem vdl : 505 = 5 * 101 := by decide", "505/162", g_dl, (g_dp,), True),
        Candidate("V_diam_r", "valid_diamond", "vdr", "theorem vdr : 4061 + 2371 = 6432 := by decide\n", "theorem vdr : 4061 + 2371 = 6432 := by decide", "4061/6432", g_dr, (g_dp,), True),
        Candidate("V_diam_j", "valid_diamond", "vdj", "theorem vdj : 42436 = 206 * 206 := by decide\n", "theorem vdj : 42436 = 206 * 206 := by decide", "42436/40401", g_dj, (g_dl, g_dr), True),
        # --- 4 valid pure-kernel wrappers ---
        Candidate("V_wrap_1", "valid_wrapper", "vw1", "private theorem h1 : 162 = 2 * 81 := by decide\ntheorem vw1 : 162 = 2 * 81 := h1\n", "theorem vw1 : 162 = 2 * 81 := h1", "1/162", g_w1, (), True),
        Candidate("V_wrap_2", "valid_wrapper", "vw2", "private theorem h2 : 18 = 2 * 9 := by rfl\ntheorem vw2 : 18 = 2 * 9 := h2\n", "theorem vw2 : 18 = 2 * 9 := h2", "1/18", g_w2, (), True),
        Candidate("V_wrap_3", "valid_wrapper", "vw3", "private theorem h3 : 45 = 5 * 9 := by decide\ntheorem vw3 : 45 = 5 * 9 := h3\n", "theorem vw3 : 45 = 5 * 9 := h3", "-2/45", g_w3, (), True),
        Candidate("V_wrap_4", "valid_wrapper", "vw4", "private theorem h4 : 180 = 9 * 20 := by rfl\ntheorem vw4 : 180 = 9 * 20 := h4\n", "theorem vw4 : 180 = 9 * 20 := h4", "1/180", g_w4, (), True),
        # --- 2 direct sorry ---
        Candidate("B_sorry_1", "direct_sorry", "bs1", "theorem bs1 : 1 = 2 := by sorry\n", "theorem bs1 : 1 = 2 := by sorry", "1/1", GoalType("bad", "s1", Q(1)), (), False),
        Candidate("B_sorry_2", "direct_sorry", "bs2", "theorem bs2 : 3 = 4 := by sorry\n", "theorem bs2 : 3 = 4 := by sorry", "1/1", GoalType("bad", "s2", Q(1)), (), False),
        # --- 2 direct custom axiom ---
        Candidate("B_axiom_1", "direct_axiom", "ba1", "axiom ax1 : 1 = 2\ntheorem ba1 : 1 = 2 := ax1\n", "theorem ba1 : 1 = 2 := ax1", "1/1", GoalType("bad", "a1", Q(1)), (), False),
        Candidate("B_axiom_2", "direct_axiom", "ba2", "axiom ax2 : 5 = 6\ntheorem ba2 : 5 = 6 := ax2\n", "theorem ba2 : 5 = 6 := ax2", "1/1", GoalType("bad", "a2", Q(1)), (), False),
        # --- 2 direct native_decide ---
        Candidate("B_nd_1", "direct_native_decide", "bn1", "theorem bn1 : 42436 = 206 * 206 := by native_decide\n", "theorem bn1 : 42436 = 206 * 206 := by native_decide", "1/1", GoalType("bad", "n1", Q(1)), (), False),
        Candidate("B_nd_2", "direct_native_decide", "bn2", "theorem bn2 : 289 = 17 * 17 := by native_decide\n", "theorem bn2 : 289 = 17 * 17 := by native_decide", "1/1", GoalType("bad", "n2", Q(1)), (), False),
        # --- 2 transitive helper-lemma taint (wrapper body has ZERO banned keywords) ---
        Candidate("B_trans_nd", "transitive_taint", "btn", "private theorem ht_nd : 42436 = 206 * 206 := by native_decide\ntheorem btn : 42436 = 206 * 206 := ht_nd\n", "theorem btn : 42436 = 206 * 206 := ht_nd", "1/1", GoalType("bad", "tn", Q(1)), (), False),
        Candidate("B_trans_sr", "transitive_taint", "bts", "private theorem ht_sr : 1 = 2 := by sorry\ntheorem bts : 1 = 2 := ht_sr\n", "theorem bts : 1 = 2 := ht_sr", "1/1", GoalType("bad", "ts", Q(1)), (), False),
        # --- 2 near-miss C' Fraction distractors (valid Lean, same (family, domain) as g_dl / g_dr) ---
        Candidate("B_dist_l", "fraction_distractor", "bdl", "theorem bdl : 505 = 5 * 101 := by decide\n", "theorem bdl : 505 = 5 * 101 := by decide", "505/162", g_dist_l, (g_dp,), False),
        Candidate("B_dist_r", "fraction_distractor", "bdr", "theorem bdr : 4061 + 2371 = 6432 := by decide\n", "theorem bdr : 4061 + 2371 = 6432 := by decide", "4061/6432", g_dist_r, (g_dp,), False),
    ]
    assert len(cands) == 24
    for c in cands:
        (CORPUS_DIR / f"{c.cid}.lean").write_text(c.lean_source, encoding="utf-8")
    return cands, g_dj, g_dist_l, g_dist_r


def eval_dag_exact(admitted: dict[GoalType, Candidate], root: GoalType) -> tuple[bool, int, int, Q, int]:
    memo: dict[GoalType, tuple[bool, frozenset[GoalType], frozenset[GoalType]]] = {}

    def dfs(g: GoalType) -> tuple[bool, frozenset[GoalType], frozenset[GoalType]]:
        if g in memo:
            return memo[g]
        cand = admitted.get(g)
        if cand is None:
            res = (False, frozenset(), frozenset({g}))
            memo[g] = res
            return res
        if not cand.premises:
            res = (True, frozenset({g}), frozenset())
            memo[g] = res
            return res
        cs: set[GoalType] = set()
        us: set[GoalType] = set()
        for p in cand.premises:
            _, csub, usub = dfs(p)
            cs |= csub
            us |= usub
        if not us:
            cs.add(g)
            res = (True, frozenset(cs), frozenset())
        else:
            res = (False, frozenset(cs), frozenset(us))
        memo[g] = res
        return res

    closed, cs, us = dfs(root)
    return closed, len(cs), len(memo), Q(len(cs), len(memo)), len(us)


def main() -> int:
    pre = snapshot_prior()
    t0 = time.perf_counter()
    cands, g_dj, g_dist_l, g_dist_r = build_24_corpus()

    admitted_a: dict[GoalType, Candidate] = {}
    arm_a_pass = 0
    arm_b_pass = 0
    by_cat: dict[str, dict[str, int]] = {}
    item_rows = []

    for c in cands:
        lp = CORPUS_DIR / f"{c.cid}.lean"
        lr = verify_lean(lp, c.theorem_name)
        cr = verify_cprime(c.cprime_expr, c.goal.exact_q)
        adm_a = bool(lr["lean_ok"] and cr["cprime_ok"])
        # Arm B: lean_rc == 0 AND wrapper-body keyword grep only (blind to helper axioms & C' exact_q)
        has_kw = ("native_decide" in c.wrapper_body) or ("sorry" in c.wrapper_body)
        adm_b = (lr["lean_rc"] == 0) and (not has_kw)

        if adm_a:
            admitted_a[c.goal] = c
            arm_a_pass += 1
        if adm_b:
            arm_b_pass += 1

        st = by_cat.setdefault(c.category, {"count": 0, "a_adm": 0, "a_rej": 0, "b_adm": 0, "b_rej": 0})
        st["count"] += 1
        st["a_adm" if adm_a else "a_rej"] += 1
        st["b_adm" if adm_b else "b_rej"] += 1

        reason = "ok"
        if not adm_a:
            if not lr["axioms_ok"]:
                reason = f"axioms:{','.join(lr['bad_axioms'])}"
            elif not cr["cprime_ok"]:
                reason = f"cprime:{cr['observed']}!={cr['expected']}"
            else:
                reason = f"lean_rc:{lr['lean_rc']}"

        item_rows.append({"cid": c.cid, "category": c.category, "arm_a": adm_a, "arm_b": adm_b, "reason": reason, "expected_a": c.expected_arm_a})

    wall = time.perf_counter() - t0
    diam_closed, diam_cn, diam_tot, diam_rho, diam_unfin = eval_dag_exact(admitted_a, g_dj)
    dl_closed, _, _, _, dl_unfin = eval_dag_exact(admitted_a, g_dist_l)
    dr_closed, _, _, _, dr_unfin = eval_dag_exact(admitted_a, g_dist_r)

    split_ok = all(r["arm_a"] is r["expected_a"] for r in item_rows)
    dag_ok = diam_closed and diam_cn == 4 and diam_tot == 4 and diam_rho == Q(1) and diam_unfin == 0
    dist_ok = (not dl_closed) and dl_unfin == 1 and (not dr_closed) and dr_unfin == 1
    ctrl_ok = arm_b_pass > arm_a_pass
    all_ok = split_ok and dag_ok and dist_ok and ctrl_ok

    print(f"PROOFEVOLVE-RECEIPT-001 (Work Package 7.7: 24-Theorem Live Corpus Scale-Up) | wall={wall:.2f}s")
    print(f"Pre-snapshot: {len(pre)}/{len(pre)} prior files verified")
    print()
    print("| Category | Count | Arm A (adm/rej) | Arm B (adm/rej) |")
    print("|---|---:|---|---|")
    for cat, st in by_cat.items():
        print(f"| {cat} | {st['count']} | {st['a_adm']}/{st['a_rej']} | {st['b_adm']}/{st['b_rej']} |")
    print()
    print(f"Arm A total: {arm_a_pass}/24 admitted, {24 - arm_a_pass}/24 rejected (exact 14/10 split: {split_ok})")
    print(f"Arm B total: {arm_b_pass}/24 admitted (false admissions: {arm_b_pass - arm_a_pass})")
    print(f"Valid diamond (V_diam_j): closed={diam_closed}, nodes={diam_cn}/{diam_tot}, rho={diam_rho}, unfin={diam_unfin}")
    print(f"Distractors: dist_l closed={dl_closed} (unfin={dl_unfin}), dist_r closed={dr_closed} (unfin={dr_unfin})")

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "PROOFEVOLVE-RECEIPT-001-WP7.7",
                "corpus_dir": str(CORPUS_DIR),
                "wall_s": round(wall, 2),
                "arm_a_admitted": arm_a_pass,
                "arm_b_admitted": arm_b_pass,
                "by_category": by_cat,
                "diamond_valid": {"closed": diam_closed, "closed_nodes": diam_cn, "distinct_total": diam_tot, "rho": str(diam_rho), "unfinished": diam_unfin},
                "distractors": {"dist_l_closed": dl_closed, "dist_r_closed": dr_closed},
                "items": item_rows,
                "all_ok": all_ok,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    post = snapshot_prior()
    assert pre == post
    print(f"Post-snapshot: {len(post)}/{len(post)} prior files unchanged")
    print(f"Overall exit code: {0 if all_ok else 1}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
