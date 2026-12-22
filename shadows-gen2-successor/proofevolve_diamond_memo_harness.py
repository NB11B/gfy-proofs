#!/usr/bin/env python3
"""PROOFEVOLVE-RECEIPT-001 (Work Package 7.3):
Diamond shared-premise memoization & distractor-masking falsification.

Tests:
  1. diamond_shared_closed: distinct-node accounting counts shared premise P
     exactly ONCE (no double-counting), closes with rho == 1.
  2. diamond_shared_missing: missing shared premise P appears ONCE in the
     UNFINISHED set, with exact partial closure 0 < rho < 1.
  3. diamond_branch2_distractor: Branch 1 hits valid schema, Branch 2 asks for
     a near-miss Fraction sharing identical (family, domain). Arm A (cache keyed
     by exact GoalType including exact Fraction) rejects Branch 2 cleanly;
     Arm B (cache keyed ONLY by (family, domain)) reproduces cross-branch masking.
  4. diamond_deep_nested (depth 5): nested diamond with outer shared premise +
     mixed valid/missing leaves; exact distinct-node rational rho.

Exact fractions.Fraction / stdlib only (zero floats).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from dataclasses import dataclass
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "GLOBAL-MANIFEST-45.json"
RECEIPTS_OUT = HERE / "proofevolve_diamond_memo_receipts.json"

LOCKED_WP91: dict[pathlib.Path, str] = {
    HERE / "GLOBAL-MANIFEST-45.json": "a7c5e00132b2a782928aa5b1b867b6415a5c6f05220cf3e81a5f2ea8b1e10aa4",
    HERE / "verify_all.py": "0e26822ef0dd13486d9c48e9fdac048b6567f98c2115c044eabbfc2d67640c3e",
    HERE / "Makefile.all": "788b28c8918b69e27826cfb9a552530707b4398b84b630e25493b5de2b41dce2",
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
    verified: bool = True
    sorry_free: bool = True
    retained_profile: str = "retained"


def verify_prior_immutability() -> tuple[bool, str]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        if hashlib.sha256(p.read_bytes()).hexdigest() != entry["sha256"]:
            return (False, f"MISMATCH:{p.name}")
    for p, expected in LOCKED_WP91.items():
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            return (False, f"MISMATCH:{p.name}")
    return (True, "45/45 global manifest + 3/3 WP 9.1 files unchanged")


class DiamondStore:
    def __init__(self) -> None:
        self._schemas: list[Schema] = []

    def add(self, s: Schema) -> None:
        assert s.verified and s.sorry_free and s.retained_profile == "retained"
        self._schemas.append(s)

    def eval_typed_memo(self, root: GoalType) -> dict:
        """Arm A: memo keyed by exact GoalType (family, domain, exact_q); distinct-node accounting."""
        memo: dict[GoalType, tuple[bool, frozenset[GoalType], frozenset[GoalType]]] = {}
        raw_visits = 0

        def dfs(g: GoalType) -> tuple[bool, frozenset[GoalType], frozenset[GoalType]]:
            nonlocal raw_visits
            raw_visits += 1
            if g in memo:
                return memo[g]
            cands = [s for s in self._schemas if s.conclusion == g]
            if not cands:
                res = (False, frozenset(), frozenset({g}))
                memo[g] = res
                return res
            chosen = cands[0]
            if not chosen.premises:
                res = (True, frozenset({g}), frozenset())
                memo[g] = res
                return res
            closed_set: set[GoalType] = set()
            unfin_set: set[GoalType] = set()
            for p in chosen.premises:
                _, c_sub, u_sub = dfs(p)
                closed_set |= c_sub
                unfin_set |= u_sub
            if not unfin_set:
                closed_set.add(g)
                res = (True, frozenset(closed_set), frozenset())
            else:
                res = (False, frozenset(closed_set), frozenset(unfin_set))
            memo[g] = res
            return res

        closed, closed_nodes, unfinished_nodes = dfs(root)
        # Distinct total nodes = all distinct visited goals
        distinct_total = len(memo)
        rho = Q(len(closed_nodes), distinct_total)
        return {
            "closed": closed,
            "closed_nodes": len(closed_nodes),
            "distinct_total": distinct_total,
            "raw_visits": raw_visits,
            "unfinished_count": len(unfinished_nodes),
            "unfinished": sorted(f"{g.family}/{g.domain}={g.exact_q}" for g in unfinished_nodes),
            "rho": str(rho),
            "rho_q": rho,
            "masked_distractor": False,
        }

    def eval_naive_memo(self, root: GoalType) -> dict:
        """Arm B: NEGATIVE CONTROL — cache keyed ONLY by (family, domain), omitting exact_q."""
        naive_memo: dict[tuple[str, str], tuple[bool, GoalType, frozenset[GoalType], frozenset[GoalType]]] = {}
        masked_distractor = False

        def dfs(g: GoalType) -> tuple[bool, frozenset[GoalType], frozenset[GoalType]]:
            nonlocal masked_distractor
            key = (g.family, g.domain)
            if key in naive_memo:
                c_ok, cached_goal, c_sub, u_sub = naive_memo[key]
                if cached_goal.exact_q != g.exact_q and c_ok:
                    masked_distractor = True
                return (c_ok, c_sub, u_sub)
            cands = [s for s in self._schemas if s.conclusion == g]
            if not cands:
                res = (False, g, frozenset(), frozenset({g}))
                naive_memo[key] = res
                return (False, frozenset(), frozenset({g}))
            chosen = cands[0]
            if not chosen.premises:
                res = (True, g, frozenset({g}), frozenset())
                naive_memo[key] = res
                return (True, frozenset({g}), frozenset())
            closed_set: set[GoalType] = set()
            unfin_set: set[GoalType] = set()
            for p in chosen.premises:
                _, c_sub, u_sub = dfs(p)
                closed_set |= c_sub
                unfin_set |= u_sub
            if not unfin_set:
                closed_set.add(g)
                res = (True, g, frozenset(closed_set), frozenset())
                naive_memo[key] = res
                return (True, frozenset(closed_set), frozenset())
            res = (False, g, frozenset(closed_set), frozenset(unfin_set))
            naive_memo[key] = res
            return (False, frozenset(closed_set), frozenset(unfin_set))

        closed, closed_nodes, unfinished_nodes = dfs(root)
        distinct_total = len(naive_memo)
        rho = Q(len(closed_nodes), distinct_total)
        return {
            "closed": closed,
            "closed_nodes": len(closed_nodes),
            "distinct_total": distinct_total,
            "unfinished_count": len(unfinished_nodes),
            "rho": str(rho),
            "rho_q": rho,
            "masked_distractor": masked_distractor,
        }


def build_cases() -> list[tuple[str, DiamondStore, GoalType, dict]]:
    cases = []

    # 1. diamond_shared_closed: root -> (L, R), L -> P, R -> P (4 distinct nodes, 5 raw visits)
    s1 = DiamondStore()
    p1 = GoalType("sep_zero", "shared_p", Q(289, 324))
    l1 = GoalType("diam1", "left", Q(1, 3))
    r1 = GoalType("diam1", "right", Q(2, 3))
    root1 = GoalType("diam1", "root", Q(1, 1))
    s1.add(Schema("P1", (), p1))
    s1.add(Schema("L1", (p1,), l1))
    s1.add(Schema("R1", (p1,), r1))
    s1.add(Schema("ROOT1", (l1, r1), root1))
    cases.append(("diamond_shared_closed", s1, root1, {"closed": True, "closed_nodes": 4, "distinct_total": 4, "raw_visits": 5, "unfinished": 0}))

    # 2. diamond_shared_missing: shared premise P missing (4 distinct nodes, 1 closed=none, 1 distinct unfinished=P)
    s2 = DiamondStore()
    p2 = GoalType("open", "shared_missing", Q(505, 162))
    l2 = GoalType("diam2", "left", Q(1, 3))
    r2 = GoalType("diam2", "right", Q(2, 3))
    root2 = GoalType("diam2", "root", Q(1, 1))
    ok_leaf2 = GoalType("series_tail", "exp_ok", Q(2, 9))
    s2.add(Schema("OK2", (), ok_leaf2))
    s2.add(Schema("L2", (ok_leaf2, p2), l2))
    s2.add(Schema("R2", (p2,), r2))
    s2.add(Schema("ROOT2", (l2, r2), root2))
    # Distinct nodes: ROOT2, L2, OK2, P2, R2 = 5; closed={OK2} (1); unfinished={P2} (1) -> rho=1/5
    cases.append(("diamond_shared_missing", s2, root2, {"closed": False, "closed_nodes": 1, "distinct_total": 5, "unfinished": 1}))

    # 3. diamond_branch2_distractor: Branch 1 closes on (arctan_rem, pi_2t, 505/162);
    #    Branch 2 requires (arctan_rem, pi_2t, 505/163) which has NO schema!
    s3 = DiamondStore()
    b1_ok = GoalType("arctan_rem", "pi_2t", Q(505, 162))
    b2_bad = GoalType("arctan_rem", "pi_2t", Q(505, 163))  # same (family, domain), different Fraction!
    l3 = GoalType("diam3", "branch1", Q(1, 2))
    r3 = GoalType("diam3", "branch2", Q(1, 2))
    root3 = GoalType("diam3", "root", Q(1, 1))
    s3.add(Schema("B1_VALID", (), b1_ok))
    s3.add(Schema("L3", (b1_ok,), l3))
    s3.add(Schema("R3", (b2_bad,), r3))
    s3.add(Schema("ROOT3", (l3, r3), root3))
    # Distinct nodes: ROOT3, L3, B1_VALID, R3, B2_BAD = 5; closed={B1_VALID, L3} (2); unfinished={B2_BAD} (1)
    cases.append(("diamond_branch2_distractor", s3, root3, {"closed": False, "closed_nodes": 2, "distinct_total": 5, "unfinished": 1, "arm_b_must_mask": True}))

    # 4. diamond_deep_nested (depth 5): outer shared premise + nested valid/missing leaves
    s4 = DiamondStore()
    outer_p = GoalType("thirds", "exact_T", Q(1, 3))
    miss_leaf = GoalType("open", "deep_missing", Q(17, 19))
    n1 = GoalType("nd5", "l1", Q(2, 9))
    n2 = GoalType("nd5", "l2", Q(49, 18))
    n3 = GoalType("nd5", "r1", Q(5, 96))
    n4 = GoalType("nd5", "r2", Q(-2, 45))
    mid_l = GoalType("nd5", "mid_l", Q(289, 324))
    mid_r = GoalType("nd5", "mid_r", Q(4061, 6432))
    root4 = GoalType("nd5", "root", Q(1, 1))
    s4.add(Schema("OUTER_P", (), outer_p))
    s4.add(Schema("N1", (outer_p,), n1))
    s4.add(Schema("N2", (n1,), n2))
    s4.add(Schema("N3", (outer_p, miss_leaf), n3))
    s4.add(Schema("N4", (n3,), n4))
    s4.add(Schema("MID_L", (n2,), mid_l))
    s4.add(Schema("MID_R", (n4,), mid_r))
    s4.add(Schema("ROOT4", (mid_l, mid_r), root4))
    # Distinct nodes: root4, mid_l, n2, n1, outer_p, mid_r, n4, n3, miss_leaf = 9
    # Closed: {outer_p, n1, n2, mid_l} = 4; Unfinished: {miss_leaf} = 1 -> rho = 4/9
    cases.append(("diamond_deep_nested", s4, root4, {"closed": False, "closed_nodes": 4, "distinct_total": 9, "unfinished": 1}))

    return cases


def main() -> int:
    imm_ok, imm_msg = verify_prior_immutability()
    assert imm_ok, imm_msg

    cases = build_cases()
    print("PROOFEVOLVE-RECEIPT-001 (Work Package 7.3: Diamond Memoization & Distractor Masking)")
    print(f"Immutability: {imm_msg}")
    print()
    print("| Case | Arm A closed | Arm A nodes (closed/dist) | Arm A rho | Arm A unfin | Arm B closed | Arm B masked | Pass |")
    print("|---|---|---|---:|---:|---|---|---|")

    all_ok = True
    json_rows = []
    for name, store, root, exp in cases:
        a = store.eval_typed_memo(root)
        b = store.eval_naive_memo(root)

        a_ok = (
            a["closed"] == exp["closed"]
            and a["closed_nodes"] == exp["closed_nodes"]
            and a["distinct_total"] == exp["distinct_total"]
            and a["unfinished_count"] == exp["unfinished"]
            and (not a["masked_distractor"])
        )
        if "raw_visits" in exp:
            a_ok = a_ok and (a["raw_visits"] == exp["raw_visits"])
        b_ok = True
        if exp.get("arm_b_must_mask"):
            b_ok = b["masked_distractor"] is True and b["closed"] is True

        ok = a_ok and b_ok
        if not ok:
            all_ok = False

        print(
            f"| {name} | {a['closed']} | {a['closed_nodes']}/{a['distinct_total']} "
            f"| {a['rho']} | {a['unfinished_count']} | {b['closed']} | {b['masked_distractor']} | {'PASS' if ok else 'FAIL'} |"
        )
        json_rows.append({
            "case": name,
            "arm_a": {k: v for k, v in a.items() if k != "rho_q"},
            "arm_b": {k: v for k, v in b.items() if k != "rho_q"},
            "pass": ok,
        })

    RECEIPTS_OUT.write_text(
        json.dumps(
            {
                "ticket": "PROOFEVOLVE-RECEIPT-001-WP7.3",
                "all_ok": all_ok,
                "rows": json_rows,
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
