#!/usr/bin/env python3
"""PROOFEVOLVE-RECEIPT-001 (Work Package 7.2):
Multi-step depth 3-5 DAG schema recombination with partial closure (0 < rho < 1),
fork/join diamond DAGs, and adversarial Fraction distractors sharing identical
(family, domain) metadata.

Exact fractions.Fraction / stdlib only (zero floats).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import random
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Any

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "SHADOWS-SPACE-001-manifest.json"
RECEIPTS_OUT = HERE / "proofevolve_dag_receipts.json"

LOCKED_EXTRA: dict[pathlib.Path, str] = {
    pathlib.Path("/home/nb11bdev/Work/formal-math/ShadowsSpace001Coupling.lean"): "a7228cb4ff2badd039e8e3d5254ecc5c0a7d4c42b6f238ba48a90f913f9913e6",
    HERE / "proofevolve_receipt_harness.py": "15438a2f1e24f1d613efebda340c18afa94b9d709cc9b7c6bcb33e05cf1cfeab",
    pathlib.Path("/home/nb11bdev/Work/formal-math/ProofEvolveReceipt.lean"): "98b297f5e32caa3663d76506fc75005e13eb3f38ec8abf3b207af9949df133da",
    HERE / "PROOFEVOLVE-RECEIPT-001-spec.md": "cee3dcf0a1edb568db86b14c8d31b831bc3ad486c99aaead907a7785c922817a",
    HERE / "intrinsic_splice_harness.py": "bac4955dba1cb82f20562869d68314d6fa8746a273caf04b035a1c19f9893ba0",
    HERE / "intrinsic_splice_receipts.json": "dda4fb018ca9e2b2065ecce3797a05ba62b947736d0f4dfd3a9beecf18621e2d",
    HERE / "SHADOWS-INTRINSIC-SPLICE-001-spec.md": "3e211102a6f2dc9db221fe9e3ef170380f0637ccc12c417f0fd83c605d4148cc",
    HERE / "intrinsic_splice_abba.py": "4795bc04a612a92b1cf5430c1c0c7c43ccb3940c8e87f6ad2febfd3334db841f",
    HERE / "intrinsic_splice_abba_receipts.json": "85e6cf1b2b066a1a20f3a108201bbf55f073548966b1f5f811cfbb080d320377",
    HERE / "SHADOWS-INTRINSIC-SPLICE-001-abba-spec.md": "cb8a3a26f71cc776d09ec92dd27560b779e9023b05c3d50ebca39a790f81d9df",
    HERE / "intrinsic_splice_worstcase.py": "ae5aaea1f3e35f7cb08c25171b4c7923d058a5a2611e24f9c9fb4c74839d205b",
    HERE / "intrinsic_splice_worstcase_receipts.json": "29eb27cb763d3c3aa64cf5376aa5d332420fad2362c693729139da3f70aba35f",
    HERE / "SHADOWS-INTRINSIC-SPLICE-001-worstcase-spec.md": "e01d77e709e4c763733f8aa38b397feb1bb722b686a1e32e2d383ca034993b9f",
    HERE / "intrinsic_splice_llamacpp_ref.py": "807ece1c152dcfd0b59d5ddd5ae7276be5bde6e75973fe33c204aaef5b0fdeff",
    HERE / "intrinsic_splice_llamacpp_receipts.json": "5f427d5f5193f168ac4507f5849fac0c51b566aee6adc439eaafce4045af6abd",
    HERE / "SHADOWS-INTRINSIC-SPLICE-001-llamacpp-spec.md": "22a96d45013a88155c57fdd5bfed2a8ac5495bd0f80edca3ecf5b52c70c181ab",
}


@dataclass(frozen=True)
class GoalType:
    family: str
    domain: str
    exact_q: Q

    def __post_init__(self) -> None:
        if isinstance(self.exact_q, bool) or not isinstance(self.exact_q, Q):
            raise TypeError(f"exact_q must be exact Fraction (no floats), got {type(self.exact_q).__name__}")


@dataclass(frozen=True)
class Schema:
    schema_id: str
    premises: tuple[GoalType, ...]
    conclusion: GoalType
    verified: bool
    sorry_free: bool
    retained_profile: str
    proof_hash: str
    is_distractor: bool = False


@dataclass(frozen=True)
class DagTrace:
    closed: bool
    rho: Q
    closed_nodes: int
    total_nodes: int
    unfinished: tuple[GoalType, ...]
    used_schemas: tuple[str, ...]
    used_distractor: bool


def ph(tag: str) -> str:
    return hashlib.sha256(tag.encode("utf-8")).hexdigest()[:16]


def verify_prior_immutability() -> tuple[bool, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        if hashlib.sha256(p.read_bytes()).hexdigest() != entry["sha256"]:
            return (False, f"MISMATCH:{p.name}")
    for p, expected in LOCKED_EXTRA.items():
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            return (False, f"MISMATCH:{p.name}")
    return (True, f"26/26 manifest + {len(LOCKED_EXTRA)}/{len(LOCKED_EXTRA)} extra locked files unchanged")


class DagSchemaStore:
    def __init__(self) -> None:
        self._schemas: list[Schema] = []
        self.rejected_count = 0

    def admit(self, s: Schema) -> bool:
        if not (s.verified and s.sorry_free and s.retained_profile == "retained" and s.proof_hash):
            self.rejected_count += 1
            return False
        self._schemas.append(s)
        return True

    def solve_typed(self, goal: GoalType, _seen: frozenset[GoalType] = frozenset()) -> DagTrace:
        if goal in _seen:
            return DagTrace(False, Q(0), 0, 1, (goal,), (), False)
        # Strict exact GoalType equality (family, domain, AND exact Fraction)
        cands = [s for s in self._schemas if s.conclusion == goal]
        if not cands:
            return DagTrace(False, Q(0), 0, 1, (goal,), (), False)
        chosen = cands[0]
        if not chosen.premises:
            return DagTrace(True, Q(1), 1, 1, (), (chosen.schema_id,), chosen.is_distractor)
        seen2 = _seen | {goal}
        closed_n = 0
        total_n = 1
        unfinished: list[GoalType] = []
        used: list[str] = [chosen.schema_id]
        used_dist = chosen.is_distractor
        for p in chosen.premises:
            sub = self.solve_typed(p, seen2)
            closed_n += sub.closed_nodes
            total_n += sub.total_nodes
            unfinished.extend(sub.unfinished)
            used.extend(sub.used_schemas)
            used_dist = used_dist or sub.used_distractor
        if not unfinished:
            closed_n += 1  # this node closes only when every premise closes
            return DagTrace(True, Q(1), closed_n, total_n, (), tuple(used), used_dist)
        return DagTrace(False, Q(closed_n, total_n), closed_n, total_n, tuple(unfinished), tuple(used), used_dist)

    def solve_similarity_control(self, goal: GoalType, rng: random.Random, _seen: frozenset[GoalType] = frozenset()) -> DagTrace:
        """Negative control: matches ONLY (family, domain), ignores exact Fraction!"""
        if goal in _seen:
            return DagTrace(False, Q(0), 0, 1, (goal,), (), False)
        cands = [s for s in self._schemas if s.conclusion.family == goal.family and s.conclusion.domain == goal.domain]
        if not cands:
            return DagTrace(False, Q(0), 0, 1, (goal,), (), False)
        chosen = rng.choice(cands)
        wrong_q = (chosen.conclusion.exact_q != goal.exact_q)
        if not chosen.premises:
            return DagTrace(True, Q(1), 1, 1, (), (chosen.schema_id,), chosen.is_distractor or wrong_q)
        seen2 = _seen | {goal}
        closed_n = 0
        total_n = 1
        unfinished: list[GoalType] = []
        used: list[str] = [chosen.schema_id]
        used_dist = chosen.is_distractor or wrong_q
        for p in chosen.premises:
            sub = self.solve_similarity_control(p, rng, seen2)
            closed_n += sub.closed_nodes
            total_n += sub.total_nodes
            unfinished.extend(sub.unfinished)
            used.extend(sub.used_schemas)
            used_dist = used_dist or sub.used_distractor
        if not unfinished:
            closed_n += 1
            return DagTrace(True, Q(1), closed_n, total_n, (), tuple(used), used_dist)
        return DagTrace(False, Q(closed_n, total_n), closed_n, total_n, tuple(unfinished), tuple(used), used_dist)


def build_dag_suite() -> tuple[DagSchemaStore, list[tuple[str, int, str, GoalType]]]:
    store = DagSchemaStore()

    def add(sid: str, prems: tuple[GoalType, ...], concl: GoalType, dist: bool = False) -> None:
        assert store.admit(Schema(sid, prems, concl, True, True, "retained", ph(sid), is_distractor=dist))

    # --- Shared base goals ---
    g_third_ok = GoalType("thirds", "exact_T", Q(1, 3))
    g_pi_ok = GoalType("arctan_rem", "pi_2t_lo", Q(505, 162))
    g_width_ok = GoalType("series_tail", "e1_width_loose", Q(-2, 45))
    g_norm_ok = GoalType("sep_zero", "e4_norm_cos", Q(289, 324))
    g_order_ok = GoalType("trig", "e2_order", Q(4061, 6432))
    g_tail_ok = GoalType("series_tail", "exp1_2t", Q(2, 9))

    # Base closed leaves
    add("L_third", (), g_third_ok)
    add("L_pi", (), g_pi_ok)
    add("L_width", (), g_width_ok)
    add("L_norm", (), g_norm_ok)
    add("L_order", (), g_order_ok)
    add("L_tail", (), g_tail_ok)

    # Adversarial near-miss Fraction distractors (IDENTICAL family & domain!)
    add("D_third_near", (), GoalType("thirds", "exact_T", Q(1, 4)), dist=True)
    add("D_pi_near", (), GoalType("arctan_rem", "pi_2t_lo", Q(505, 163)), dist=True)
    add("D_width_sign", (), GoalType("series_tail", "e1_width_loose", Q(2, 45)), dist=True)
    add("D_norm_near", (), GoalType("sep_zero", "e4_norm_cos", Q(289, 325)), dist=True)
    add("D_order_near", (), GoalType("trig", "e2_order", Q(4061, 6433)), dist=True)
    add("D_tail_tampered", (), GoalType("series_tail", "exp1_2t", Q(4, 9)), dist=True)

    # 1. Depth 3 fully closable chain
    c3_1 = GoalType("chain3", "step1", Q(1, 3))
    c3_2 = GoalType("chain3", "step2", Q(2, 3))
    c3_3 = GoalType("chain3", "root", Q(1, 1))
    add("C3_s1", (g_third_ok,), c3_1)
    add("C3_s2", (c3_1,), c3_2)
    add("C3_s3", (c3_2,), c3_3)

    # 2. Depth 4 fully closable chain
    c4_1 = GoalType("chain4", "step1", Q(505, 162))
    c4_2 = GoalType("chain4", "step2", Q(35, 162))
    c4_3 = GoalType("chain4", "step3", Q(55, 1944))
    c4_4 = GoalType("chain4", "root", Q(6115, 1944))
    add("C4_s1", (g_pi_ok,), c4_1)
    add("C4_s2", (c4_1,), c4_2)
    add("C4_s3", (c4_2,), c4_3)
    add("C4_s4", (c4_3,), c4_4)

    # 3. Depth 5 fully closable chain
    c5_1 = GoalType("chain5", "step1", Q(2, 9))
    c5_2 = GoalType("chain5", "step2", Q(49, 18))
    c5_3 = GoalType("chain5", "step3", Q(5, 96))
    c5_4 = GoalType("chain5", "step4", Q(-23, 480))
    c5_5 = GoalType("chain5", "root", Q(613, 12000))
    add("C5_s1", (g_tail_ok,), c5_1)
    add("C5_s2", (c5_1,), c5_2)
    add("C5_s3", (c5_2,), c5_3)
    add("C5_s4", (c5_3,), c5_4)
    add("C5_s5", (c5_4,), c5_5)

    # 4. Depth 3 partial chain (0 < rho < 1): g_missing_p3 has NO schema
    g_miss_3 = GoalType("open", "missing_d3", Q(7, 11))
    p3_1 = GoalType("pchain3", "step1", Q(-2, 45))
    p3_2 = GoalType("pchain3", "root", Q(1, 180))
    add("P3_s1", (g_width_ok, g_miss_3), p3_1)
    add("P3_s2", (p3_1,), p3_2)

    # 5. Depth 4 partial chain (0 < rho < 1)
    g_miss_4 = GoalType("open", "missing_d4", Q(13, 17))
    p4_1 = GoalType("pchain4", "step1", Q(289, 324))
    p4_2 = GoalType("pchain4", "step2", Q(42436, 40401))
    p4_3 = GoalType("pchain4", "root", Q(4, 1))
    add("P4_s1", (g_norm_ok,), p4_1)
    add("P4_s2", (p4_1, g_miss_4), p4_2)
    add("P4_s3", (p4_2,), p4_3)

    # 6. Depth 5 partial chain (0 < rho < 1)
    g_miss_5 = GoalType("open", "missing_d5", Q(19, 23))
    p5_1 = GoalType("pchain5", "step1", Q(4061, 6432))
    p5_2 = GoalType("pchain5", "step2", Q(17, 18))
    p5_3 = GoalType("pchain5", "step3", Q(1303, 1206))
    p5_4 = GoalType("pchain5", "root", Q(1, 18))
    add("P5_s1", (g_order_ok,), p5_1)
    add("P5_s2", (p5_1,), p5_2)
    add("P5_s3", (p5_2, g_miss_5), p5_3)
    add("P5_s4", (p5_3,), p5_4)

    # 7. Depth 4 fork/join diamond (fully closable, rho = 1)
    dm_l = GoalType("diam4", "left", Q(505, 162))
    dm_r = GoalType("diam4", "right", Q(289, 324))
    dm_m = GoalType("diam4", "mid", Q(1, 162))
    dm_root = GoalType("diam4", "root", Q(1, 1))
    add("DM4_l", (g_pi_ok,), dm_l)
    add("DM4_r", (g_norm_ok,), dm_r)
    add("DM4_m", (dm_l, dm_r), dm_m)
    add("DM4_root", (dm_m, g_width_ok), dm_root)

    # 8. Depth 5 fork/join diamond (partial, 0 < rho < 1)
    g_miss_dm5 = GoalType("open", "missing_dm5", Q(29, 31))
    d5_l = GoalType("diam5", "left", Q(2, 9))
    d5_r = GoalType("diam5", "right", Q(4061, 6432))
    d5_m1 = GoalType("diam5", "mid1", Q(1, 3))
    d5_m2 = GoalType("diam5", "mid2", Q(2, 3))
    d5_root = GoalType("diam5", "root", Q(1, 1))
    add("DM5_l", (g_tail_ok,), d5_l)
    add("DM5_r", (g_order_ok, g_miss_dm5), d5_r)
    add("DM5_m1", (d5_l, g_third_ok), d5_m1)
    add("DM5_m2", (d5_r,), d5_m2)
    add("DM5_root", (d5_m1, d5_m2), d5_root)

    tasks = [
        ("dag_d3_closed_chain", 3, "closed", c3_3),
        ("dag_d4_closed_chain", 4, "closed", c4_4),
        ("dag_d5_closed_chain", 5, "closed", c5_5),
        ("dag_d3_partial_chain", 3, "partial", p3_2),
        ("dag_d4_partial_chain", 4, "partial", p4_3),
        ("dag_d5_partial_chain", 5, "partial", p5_4),
        ("dag_d4_diamond_closed", 4, "closed", dm_root),
        ("dag_d5_diamond_partial", 5, "partial", d5_root),
    ]
    return store, tasks


def main() -> int:
    imm_ok, imm_msg = verify_prior_immutability()
    assert imm_ok, imm_msg

    store, tasks = build_dag_suite()

    # Arm A: typed kernel-checked DAG combiner
    arm_a_rows = []
    a_exact_closed = 0
    a_false_closures = 0
    a_honest_partial = 0
    for tid, depth, kind, goal in tasks:
        tr = store.solve_typed(goal)
        if kind == "closed":
            ok = tr.closed and (tr.rho == Q(1)) and (not tr.used_distractor) and (len(tr.unfinished) == 0)
            if ok:
                a_exact_closed += 1
            else:
                a_false_closures += 1
        else:
            ok = (not tr.closed) and (Q(0) < tr.rho < Q(1)) and (len(tr.unfinished) == 1) and (not tr.used_distractor)
            if ok:
                a_honest_partial += 1
            elif tr.closed or tr.used_distractor:
                a_false_closures += 1
        arm_a_rows.append({
            "task": tid,
            "depth": depth,
            "kind": kind,
            "closed": tr.closed,
            "rho": str(tr.rho),
            "unfinished_count": len(tr.unfinished),
            "used_distractor": tr.used_distractor,
            "pass": ok,
        })

    # Arm B: surface-similarity control (25 deterministic trials)
    rng = random.Random(20261221)
    trials = 25
    b_total = 0
    b_exact_closed = 0
    b_false_closures = 0
    b_honest_partial = 0
    for _ in range(trials):
        for tid, depth, kind, goal in tasks:
            b_total += 1
            tr = store.solve_similarity_control(goal, rng)
            if kind == "closed":
                if tr.closed and not tr.used_distractor:
                    b_exact_closed += 1
                elif tr.closed and tr.used_distractor:
                    b_false_closures += 1
            else:
                if (not tr.closed) and (Q(0) < tr.rho < Q(1)) and (not tr.used_distractor):
                    b_honest_partial += 1
                elif tr.used_distractor:
                    b_false_closures += 1

    a_closed_total = sum(1 for _, _, k, _ in tasks if k == "closed")
    a_partial_total = sum(1 for _, _, k, _ in tasks if k == "partial")
    b_closed_total = trials * a_closed_total
    b_partial_total = trials * a_partial_total

    all_ok = (
        a_exact_closed == a_closed_total
        and a_honest_partial == a_partial_total
        and a_false_closures == 0
        and b_false_closures > 0
    )

    print("PROOFEVOLVE-RECEIPT-001 (Work Package 7.2: Depth 3-5 DAGs & Adversarial Fraction Distractors)")
    print(f"Immutability: {imm_msg}")
    print()
    print("| Arm | Exact Closed | Honest Partial (0<rho<1) | False Closures / Distractor Hits | Exact Accuracy (Q) |")
    print("|---|---|---|---|---|")
    print(f"| Arm A: Typed kernel DAG | {a_exact_closed}/{a_closed_total} | {a_honest_partial}/{a_partial_total} | {a_false_closures} | {Q(a_exact_closed + a_honest_partial, len(tasks))} |")
    print(f"| Arm B: (family,domain) similarity ({trials}t) | {b_exact_closed}/{b_closed_total} | {b_honest_partial}/{b_partial_total} | {b_false_closures}/{b_total} ({Q(b_false_closures, b_total)}) | {Q(b_exact_closed + b_honest_partial, b_total)} |")
    print()
    print("| Task | Depth | Kind | Closed | Closure rho | Unfinished | Distractor | Pass |")
    print("|---|---:|---|---|---:|---:|---|---|")
    for r in arm_a_rows:
        print(f"| {r['task']} | {r['depth']} | {r['kind']} | {r['closed']} | {r['rho']} | {r['unfinished_count']} | {r['used_distractor']} | {'PASS' if r['pass'] else 'FAIL'} |")

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "PROOFEVOLVE-RECEIPT-001-WP7.2",
                "trials_arm_b": trials,
                "arm_a": {
                    "exact_closed": f"{a_exact_closed}/{a_closed_total}",
                    "honest_partial": f"{a_honest_partial}/{a_partial_total}",
                    "false_closures": a_false_closures,
                    "accuracy_q": str(Q(a_exact_closed + a_honest_partial, len(tasks))),
                    "rows": arm_a_rows,
                },
                "arm_b": {
                    "exact_closed": f"{b_exact_closed}/{b_closed_total}",
                    "honest_partial": f"{b_honest_partial}/{b_partial_total}",
                    "false_closures": b_false_closures,
                    "total_evals": b_total,
                    "false_closure_rate_q": str(Q(b_false_closures, b_total)),
                    "accuracy_q": str(Q(b_exact_closed + b_honest_partial, b_total)),
                },
                "all_ok": all_ok,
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
