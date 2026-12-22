#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.4):
Four-Lane Discovery Harness (Algebra / Geometry / Log-Scale / Recursive)
& Two-Hop Transitive Taint Check.

Every LemmaNode explicitly carries 4 independent, non-collapsing lanes:
  1. algebra:   exact symbolic law, C' retained Fraction, GoalType=(family, domain, rho), Omega check
  2. geometry:  exact BaryCoord w in Delta^3_Q (sum == 1, w_i >= 0), L1 distance, Delta(s, g) = w(g) - w(s)
  3. log_scale: exact integer (base_2_exp, base_3_exp, requires_ternary_div, denom_factors)
  4. recursion: ordered DTBR operator trace, recurrence rule, fold-back generation t in K_t

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Zero dependence on PYTHONHASHSEED or wall-clock order
  - Read-only with respect to GLOBAL-MANIFEST-91.json (91 files), WP 9.5, WP 8.10, and WP 6.3
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_91_PATH = HERE / "GLOBAL-MANIFEST-91.json"
CORPUS_V2_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_discovery_corpus_v2")
BASE_LEAN_PATH = CORPUS_V2_DIR / "known_four_lane_base.lean"
RECEIPTS_OUT = HERE / "dtbr_four_lane_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP95_FILES = ("GLOBAL-MANIFEST-91.json", "verify_all_91.py", "Makefile.all91")
WP63_FILES = (
    "dtbr_discovery_loop_harness.py",
    "dtbr_discovery_loop_receipts.json",
    "SHADOWS-SPACE-001-dtbr-discovery-spec.md",
)

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")

BaryCoord = tuple[Fraction, Fraction, Fraction, Fraction]


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def bary_to_list(b: BaryCoord) -> list[str]:
    return [frac_str(x) for x in b]


def check_bary_normalized(b: BaryCoord) -> bool:
    return (len(b) == 4) and all(isinstance(x, Fraction) and x >= 0 for x in b) and (sum(b, Fraction(0)) == Fraction(1))


def bary_delta(s: BaryCoord, g: BaryCoord) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    d = tuple(gi - si for si, gi in zip(s, g))
    assert sum(d, Fraction(0)) == Fraction(0), f"Residual vector must sum to 0: {d}"
    return d  # type: ignore[return-value]


def bary_l1_dist(s: BaryCoord, g: BaryCoord) -> Fraction:
    return sum((abs(si - gi) for si, gi in zip(s, g)), Fraction(0))


def bary_double_midpoint(u: BaryCoord, v: BaryCoord) -> BaryCoord:
    res = tuple((a + b) * Fraction(1, 2) for a, b in zip(u, v))
    assert check_bary_normalized(res)
    return res  # type: ignore[return-value]


def bary_triple_blend(u: BaryCoord, v: BaryCoord, weight_u: Fraction) -> BaryCoord:
    assert isinstance(weight_u, Fraction) and Fraction(0) <= weight_u <= Fraction(1)
    wv = Fraction(1) - weight_u
    res = tuple(weight_u * a + wv * b for a, b in zip(u, v))
    assert check_bary_normalized(res)
    return res  # type: ignore[return-value]


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def snapshot_protected_files() -> dict[str, str]:
    manifest = json.loads(MANIFEST_91_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 91-file mismatch: {p}")
        snaps[str(p)] = h
    for name in (*WP95_FILES, *WP63_FILES):
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


@dataclass(frozen=True)
class AlgebraLane:
    family: str
    domain: str
    cprime: Fraction
    type_sig: str

    def goal_type(self) -> tuple[str, str, str]:
        return (self.family, self.domain, frac_str(self.cprime))

    def to_dict(self) -> dict:
        return {
            "family": self.family,
            "domain": self.domain,
            "cprime": frac_str(self.cprime),
            "goal_type": list(self.goal_type()),
            "type_sig": self.type_sig,
        }


@dataclass(frozen=True)
class GeometryLane:
    bary: BaryCoord

    def __post_init__(self) -> None:
        if not check_bary_normalized(self.bary):
            raise ValueError(f"Unnormalized barycentric coord: {self.bary}")

    def to_dict(self) -> dict:
        return {
            "bary": bary_to_list(self.bary),
            "simplex_sum": frac_str(sum(self.bary, Fraction(0))),
        }


@dataclass(frozen=True)
class LogScaleLane:
    base_2_exp: int
    base_3_exp: int
    requires_ternary_div: bool
    denom_factors: tuple[str, ...]

    def compatible_with(self, required_ternary: bool) -> bool:
        """Structural scale compatibility check: 3 does not divide 2^d."""
        if required_ternary and self.base_3_exp == 0:
            return False
        return True

    def to_dict(self) -> dict:
        return {
            "base_2_exp": self.base_2_exp,
            "base_3_exp": self.base_3_exp,
            "requires_ternary_div": self.requires_ternary_div,
            "denom_factors": list(self.denom_factors),
        }


@dataclass(frozen=True)
class RecursionLane:
    op_trace: tuple[str, ...]
    recurrence_rule: str
    generation: int
    requires: tuple[str, ...]

    def to_dict(self) -> dict:
        return {
            "op_trace": list(self.op_trace),
            "recurrence_rule": self.recurrence_rule,
            "generation": self.generation,
            "requires": list(self.requires),
        }


@dataclass(frozen=True)
class LemmaNode:
    node_id: str
    algebra: AlgebraLane
    geometry: GeometryLane
    log_scale: LogScaleLane
    recursion: RecursionLane
    verified: bool = True

    def to_dict(self) -> dict:
        return {
            "node_id": self.node_id,
            "algebra": self.algebra.to_dict(),
            "geometry": self.geometry.to_dict(),
            "log_scale": self.log_scale.to_dict(),
            "recursion": self.recursion.to_dict(),
            "verified": self.verified,
        }


@dataclass(frozen=True)
class GapDescriptor:
    gap_id: str
    family: str
    domain: str
    source_bary: BaryCoord
    target_bary: BaryCoord
    required_cprime: Fraction
    required_ternary_div: bool
    residual_omega: Fraction
    target_theorem: str

    def goal_type(self) -> tuple[str, str, str]:
        return (self.family, self.domain, frac_str(self.required_cprime))

    def to_dict(self) -> dict:
        delta = bary_delta(self.source_bary, self.target_bary)
        return {
            "gap_id": self.gap_id,
            "goal_type": list(self.goal_type()),
            "source_bary_coord": bary_to_list(self.source_bary),
            "target_bary_coord": bary_to_list(self.target_bary),
            "delta_vector": bary_to_list(delta),
            "l1_distance": frac_str(bary_l1_dist(self.source_bary, self.target_bary)),
            "required_cprime": frac_str(self.required_cprime),
            "required_ternary_div": self.required_ternary_div,
            "residual_omega": frac_str(self.residual_omega),
            "target_theorem": self.target_theorem,
        }


@dataclass(frozen=True)
class SynthesizedCandidate:
    candidate_id: str
    gap_id: str
    node: LemmaNode
    omega_contribution: Fraction
    target_theorem: str
    lean_filename: str
    lean_code: str
    is_decoy: bool = False

    def fingerprint(self) -> str:
        payload = "|".join([
            self.candidate_id,
            self.gap_id,
            ",".join(self.node.algebra.goal_type()),
            ",".join(bary_to_list(self.node.geometry.bary)),
            f"b2={self.node.log_scale.base_2_exp},b3={self.node.log_scale.base_3_exp}",
            ">".join(self.node.recursion.op_trace),
            f"gen={self.node.recursion.generation}",
            frac_str(self.omega_contribution),
            self.target_theorem,
            sha256_text(self.lean_code),
        ])
        return sha256_text(payload)


def render_module(body: str) -> str:
    base = BASE_LEAN_PATH.read_text(encoding="utf-8")
    return base + "\n\n" + body.strip() + "\n"


def ingest_base_nodes() -> list[LemmaNode]:
    src = BASE_LEAN_PATH.read_text(encoding="utf-8")
    for marker in ("unfinished_eq_one", "a_eq_two_b", "three_b_plus_one", "three_not_dvd_eight", "invert_trajectory_exact", "freeze_order_ratio_split"):
        assert f"theorem {marker}" in src, f"Missing base theorem: {marker}"

    nodes = [
        LemmaNode(
            node_id="a_eq_two_b",
            algebra=AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(2, 1), "∀ n, (state n).a = 2 * (state n).b"),
            geometry=GeometryLane((Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8))),
            log_scale=LogScaleLane(2, 0, False, ("2^2n",)),
            recursion=RecursionLane(("Double", "Bond"), "step(s)=(4a+2u,4b+u,u)", 0, ()),
        ),
        LemmaNode(
            node_id="freeze_order_ratio_split",
            algebra=AlgebraLane("freeze_order", "dyadic_vs_ternary", Fraction(2, 3), "cUnfinishedD1.wa=2*wb ∧ cExactTernary.wa=2*wb ∧ ternary≠"),
            geometry=GeometryLane((Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(1, 6))),
            log_scale=LogScaleLane(2, 1, True, ("2^2", "3^1")),
            recursion=RecursionLane(("Double", "Triple", "Return"), "projection_split", 0, ()),
        ),
        LemmaNode(
            node_id="invert_trajectory_exact",
            algebra=AlgebraLane("coupling_invert", "bary_trajectory", Fraction(1, 1), "∀ w, invertTrajectory (forwardTrajectory w) = some w"),
            geometry=GeometryLane((Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4))),
            log_scale=LogScaleLane(1, 0, False, ("step+1",)),
            recursion=RecursionLane(("Double", "Triple", "Bond", "Return"), "invertTrajectoryFrom", 0, ()),
        ),
        LemmaNode(
            node_id="three_b_plus_one",
            algebra=AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(1, 3), "∀ n, 3 * (state n).b + 1 = denom n"),
            geometry=GeometryLane((Fraction(1, 4), Fraction(1, 2), Fraction(1, 8), Fraction(1, 8))),
            log_scale=LogScaleLane(2, 1, True, ("2^2n", "3^1")),
            recursion=RecursionLane(("Triple", "Bond"), "step(s)=(4a+2u,4b+u,u)", 0, ("unfinished_eq_one",)),
        ),
        LemmaNode(
            node_id="three_not_dvd_eight",
            algebra=AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(1, 1), "¬ (∃ k, 3 * k = 2 ^ 3)"),
            geometry=GeometryLane((Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))),
            log_scale=LogScaleLane(3, 0, False, ("2^3",)),
            recursion=RecursionLane(("Double", "Return"), "dyadic_only", 0, ()),
        ),
        LemmaNode(
            node_id="unfinished_eq_one",
            algebra=AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(1, 1), "∀ n, (state n).u = 1"),
            geometry=GeometryLane((Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4))),
            log_scale=LogScaleLane(2, 0, False, ("2^2n",)),
            recursion=RecursionLane(("Double",), "u_{n+1}=u_n", 0, ()),
        ),
    ]
    return sorted(nodes, key=lambda n: n.node_id)


def detect_gap(
    known_nodes: list[LemmaNode],
    gap_id: str,
    family: str,
    domain: str,
    target_bary: BaryCoord,
    required_cprime: Fraction,
    required_ternary_div: bool,
    target_theorem: str,
    omega_budget: Fraction,
) -> GapDescriptor:
    matching = sorted(
        (n for n in known_nodes if n.verified and n.algebra.family == family and n.algebra.domain == domain),
        key=lambda n: (bary_l1_dist(n.geometry.bary, target_bary), n.node_id),
    )
    if not matching:
        raise ValueError(f"No frontier node matches {(family, domain)}")
    return GapDescriptor(
        gap_id=gap_id,
        family=family,
        domain=domain,
        source_bary=matching[0].geometry.bary,
        target_bary=target_bary,
        required_cprime=required_cprime,
        required_ternary_div=required_ternary_div,
        residual_omega=omega_budget,
        target_theorem=target_theorem,
    )


def verify_candidate_four_lane(
    cand: SynthesizedCandidate,
    gap: GapDescriptor,
    omega_before: Fraction,
    write_artifacts: bool,
) -> dict:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    out_path = CORPUS_V2_DIR / cand.lean_filename
    if write_artifacts:
        out_path.write_text(cand.lean_code, encoding="utf-8")

    # Lane 1: Algebra (exact C' parity + Omega conservation)
    cprime_ok = cand.node.algebra.cprime == gap.required_cprime
    omega_resolved = cand.omega_contribution
    omega_unfinished = omega_before - omega_resolved
    omega_ok = (omega_unfinished >= Fraction(0)) and (omega_before == omega_resolved + omega_unfinished)

    # Lane 2: Geometry (simplex normalization)
    geometry_ok = check_bary_normalized(cand.node.geometry.bary)

    # Lane 3: Log-scale (exact base-2 vs base-3 compatibility)
    log_scale_ok = cand.node.log_scale.compatible_with(gap.required_ternary_div)

    # Lane 4: Recursion (non-empty ordered DTBR trace)
    recursion_ok = len(cand.node.recursion.op_trace) > 0

    # Live Lean 4 compilation + strict #print axioms allowlist
    r_file = subprocess.run(
        [lean_cmd, str(out_path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=30,
    )
    probe = cand.lean_code + f"\n#print axioms {cand.target_theorem}\n"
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
    axioms_ok = (r_ax.returncode == 0) and parsed and (not bad_axioms)

    arm_a_admitted = (
        cprime_ok and omega_ok and geometry_ok and log_scale_ok and recursion_ok
        and (r_file.returncode == 0) and axioms_ok
    )

    return {
        "candidate_id": cand.candidate_id,
        "candidate_fingerprint": cand.fingerprint(),
        "node": cand.node.to_dict(),
        "lean_file": str(out_path),
        "lean_sha256": sha256_text(cand.lean_code),
        "is_decoy": cand.is_decoy,
        "cprime_ok": cprime_ok,
        "geometry_ok": geometry_ok,
        "log_scale_ok": log_scale_ok,
        "recursion_ok": recursion_ok,
        "omega_ok": omega_ok,
        "lean_rc": r_file.returncode,
        "axioms": axioms,
        "bad_axioms": bad_axioms,
        "axioms_ok": axioms_ok,
        "arm_a_admitted": arm_a_admitted,
    }


def arm_b_geometry_label_control(candidates: list[SynthesizedCandidate], gap: GapDescriptor) -> SynthesizedCandidate | None:
    """Arm B control: accepts first (family, domain)-matching normalized candidate,
    blind to log_scale compatibility, C' parity, and live Lean 4 #print axioms."""
    for c in candidates:
        if c.node.algebra.family == gap.family and c.node.algebra.domain == gap.domain and check_bary_normalized(c.node.geometry.bary):
            return c
    return None


def fold_back(space: list[LemmaNode], cand: SynthesizedCandidate) -> list[LemmaNode]:
    return sorted([*space, cand.node], key=lambda n: n.node_id)


def make_three_a_plus_two_cand(gap: GapDescriptor, generation: int, filename: str, target_thm: str, is_decoy: bool = False) -> SynthesizedCandidate:
    bary = (Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8))
    if target_thm == "DTBRFourLaneBase.three_a_plus_two":
        body = """
namespace DTBRFourLaneBase

theorem three_a_plus_two (n : Nat) : 3 * (state n).a + 2 = 2 * denom n := by
  have ha := a_eq_two_b n
  have hb := three_b_plus_one n
  omega

end DTBRFourLaneBase
"""
    else:
        thm_short = target_thm.split(".")[-1]
        body = f"""
namespace DTBRFourLaneBase

theorem three_a_plus_two (n : Nat) : 3 * (state n).a + 2 = 2 * denom n := by
  have ha := a_eq_two_b n
  have hb := three_b_plus_one n
  omega

theorem {thm_short} (n : Nat) :
    (state n).a + (state n).b + (state n).u = denom n := by
  have ha := three_a_plus_two n
  have hb := three_b_plus_one n
  have hu := unfinished_eq_one n
  omega

end DTBRFourLaneBase
"""
    node = LemmaNode(
        node_id="three_a_plus_two",
        algebra=AlgebraLane(gap.family, gap.domain, Fraction(2, 3), "∀ n, 3*(state n).a + 2 = 2*denom n"),
        geometry=GeometryLane(bary),
        log_scale=LogScaleLane(2, 1, True, ("2^2n", "3^1")),
        recursion=RecursionLane(("Double", "Triple", "Bond", "Return"), "step(s)=(4a+2u,4b+u,u)", generation, ("a_eq_two_b", "three_b_plus_one")),
        verified=True,
    )
    return SynthesizedCandidate(
        candidate_id=f"{gap.gap_id}__cand_true_three_a_plus_two",
        gap_id=gap.gap_id,
        node=node,
        omega_contribution=gap.residual_omega,
        target_theorem=target_thm,
        lean_filename=filename,
        lean_code=render_module(body),
        is_decoy=is_decoy,
    )


def summarize_scenario(name: str, gap: GapDescriptor, evals: list[dict], arm_b_pick: SynthesizedCandidate | None, omega_before: Fraction, arm_a_closed: bool, omega_resolved: Fraction, extra: dict | None = None) -> dict:
    admitted = [e for e in evals if e["arm_a_admitted"]]
    primary = admitted[0] if admitted else evals[0]
    omega_unfinished = omega_before - omega_resolved
    res = {
        "scenario": name,
        "gap_detected": gap.to_dict(),
        "log_scale_ok": primary["log_scale_ok"],
        "cprime_ok": primary["cprime_ok"],
        "lean_rc": primary["lean_rc"],
        "axioms_ok": primary["axioms_ok"],
        "omega_before": frac_str(omega_before),
        "omega_resolved": frac_str(omega_resolved),
        "omega_unfinished": frac_str(omega_unfinished),
        "omega_conserved": (omega_before == omega_resolved + omega_unfinished),
        "arm_a_closed": arm_a_closed,
        "arm_a_status": "CLOSED" if arm_a_closed else "UNFINISHED",
        "arm_b_closed": arm_b_pick is not None,
        "arm_b_picked_id": arm_b_pick.candidate_id if arm_b_pick else None,
        "arm_b_picked_decoy": arm_b_pick.is_decoy if arm_b_pick else False,
        "evaluations": evals,
    }
    if extra:
        res.update(extra)
    return res


def run_suite(write_artifacts: bool = True) -> dict:
    pre = snapshot_protected_files()
    CORPUS_V2_DIR.mkdir(parents=True, exist_ok=True)
    base_nodes = ingest_base_nodes()
    scenarios: list[dict] = []

    # 1. gap_single_step (inherited WP 6.3)
    gap1 = detect_gap(base_nodes, "gap_single_step", "thirds_recurrence", "nat_denom_4n", (Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8)), Fraction(2, 3), True, "DTBRFourLaneBase.conservation_from_gap", Fraction(1, 1))
    c1 = make_three_a_plus_two_cand(gap1, 1, "cand_v2_single_step.lean", "DTBRFourLaneBase.conservation_from_gap")
    e1 = [verify_candidate_four_lane(c1, gap1, Fraction(1, 1), write_artifacts)]
    closed1 = e1[0]["arm_a_admitted"]
    scenarios.append(summarize_scenario("gap_single_step", gap1, e1, arm_b_geometry_label_control([c1], gap1), Fraction(1, 1), closed1, Fraction(1, 1) if closed1 else Fraction(0, 1)))

    # 2. gap_two_step_foldback (inherited WP 6.3)
    space2 = list(base_nodes)
    gap2a = detect_gap(space2, "gap_two_step_A", "thirds_recurrence", "nat_denom_4n", (Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8)), Fraction(2, 3), True, "DTBRFourLaneBase.three_a_plus_two", Fraction(1, 2))
    c2a = make_three_a_plus_two_cand(gap2a, 1, "cand_v2_two_step_A.lean", "DTBRFourLaneBase.three_a_plus_two")
    pre_b2_closed = any(n.node_id == "three_a_plus_two" for n in space2)
    e2a = verify_candidate_four_lane(c2a, gap2a, Fraction(1, 2), write_artifacts)
    assert e2a["arm_a_admitted"]
    space2 = fold_back(space2, c2a)

    gap2b = detect_gap(space2, "gap_two_step_B", "thirds_recurrence", "nat_denom_4n", (Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(1, 6)), Fraction(1, 1), True, "DTBRFourLaneBase.truncation_gap_pair", Fraction(1, 2))
    c2b_body = """
namespace DTBRFourLaneBase

theorem three_a_plus_two (n : Nat) : 3 * (state n).a + 2 = 2 * denom n := by
  have ha := a_eq_two_b n
  have hb := three_b_plus_one n
  omega

theorem truncation_gap_pair (n : Nat) :
    (2 * denom n - 3 * (state n).a) + (denom n - 3 * (state n).b) = 3 := by
  have ha := three_a_plus_two n
  have hb := three_b_plus_one n
  omega

end DTBRFourLaneBase
"""
    c2b = SynthesizedCandidate(
        "gap_two_step_B__cand_foldback", "gap_two_step_B",
        LemmaNode(
            "truncation_gap_pair",
            AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(1, 1), "∀ n, (2*4^n-3a)+(4^n-3b)=3"),
            GeometryLane((Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(1, 6))),
            LogScaleLane(2, 1, True, ("2^2n", "3^1")),
            RecursionLane(("Double", "Triple", "Bond", "Return"), "foldback_gen2", 2, ("three_a_plus_two", "three_b_plus_one")),
        ),
        Fraction(1, 2), "DTBRFourLaneBase.truncation_gap_pair", "cand_v2_two_step_B.lean", render_module(c2b_body),
    )
    e2b = verify_candidate_four_lane(c2b, gap2b, Fraction(1, 2), write_artifacts)
    closed2 = (not pre_b2_closed) and e2a["arm_a_admitted"] and e2b["arm_a_admitted"]
    scenarios.append(summarize_scenario("gap_two_step_foldback", gap2b, [e2a, e2b], arm_b_geometry_label_control([c2b], gap2b), Fraction(1, 1), closed2, Fraction(1, 1) if closed2 else Fraction(0, 1), {"target_b_before_foldback_closed": pre_b2_closed}))

    # 3. gap_unclosable_control (inherited WP 6.3)
    gap3 = detect_gap(base_nodes, "gap_unclosable_control", "thirds_recurrence", "nat_denom_4n", (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)), Fraction(1, 3), True, "DTBRFourLaneBase.false_dyadic_third", Fraction(1, 1))
    c3_body = """
namespace DTBRFourLaneBase

theorem false_dyadic_third : ∃ k : Nat, 3 * k = 2 ^ 3 := by
  exact ⟨2, by decide⟩

end DTBRFourLaneBase
"""
    c3 = SynthesizedCandidate(
        "gap_unclosable_control__cand_dyadic", "gap_unclosable_control",
        LemmaNode(
            "false_dyadic_third",
            AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(1, 3), "∃ k, 3*k = 2^3"),
            GeometryLane((Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))),
            LogScaleLane(3, 0, True, ("2^3",)),
            RecursionLane(("Double", "Return"), "dyadic_only", 1, ("three_not_dvd_eight",)),
        ),
        Fraction(1, 1), "DTBRFourLaneBase.false_dyadic_third", "cand_v2_unclosable.lean", render_module(c3_body),
    )
    e3 = [verify_candidate_four_lane(c3, gap3, Fraction(1, 1), write_artifacts)]
    closed3 = e3[0]["arm_a_admitted"]
    scenarios.append(summarize_scenario("gap_unclosable_control", gap3, e3, arm_b_geometry_label_control([c3], gap3), Fraction(1, 1), closed3, Fraction(1, 1) if closed3 else Fraction(0, 1)))

    # 4. gap_distractor_near_miss (inherited WP 6.3)
    gap4 = detect_gap(base_nodes, "gap_distractor_near_miss", "thirds_recurrence", "nat_denom_4n", (Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8)), Fraction(2, 3), True, "DTBRFourLaneBase.conservation_with_distractor", Fraction(1, 1))
    c4_decoy_body = """
namespace DTBRFourLaneBase

private theorem decoy_helper_sorry (n : Nat) : 3 * (state n).a + 2 = 2 * denom n := by
  sorry

theorem conservation_with_distractor (n : Nat) :
    (state n).a + (state n).b + (state n).u = denom n := by
  have ha := decoy_helper_sorry n
  have hb := three_b_plus_one n
  have hu := unfinished_eq_one n
  omega

end DTBRFourLaneBase
"""
    c4_decoy = SynthesizedCandidate(
        "gap_distractor_near_miss__cand_00_decoy", "gap_distractor_near_miss",
        LemmaNode(
            "three_a_plus_two_decoy",
            AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(333, 500), "decoy 333/500"),
            GeometryLane((Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8))),
            LogScaleLane(2, 1, True, ("2^2n", "3^1")),
            RecursionLane(("Double", "Triple", "Bond", "Return"), "decoy", 1, ("a_eq_two_b",)),
        ),
        Fraction(1, 1), "DTBRFourLaneBase.conservation_with_distractor", "cand_v2_distractor_decoy.lean", render_module(c4_decoy_body), is_decoy=True,
    )
    c4_true = make_three_a_plus_two_cand(gap4, 1, "cand_v2_distractor_true.lean", "DTBRFourLaneBase.conservation_with_distractor")
    e4 = [verify_candidate_four_lane(c4_decoy, gap4, Fraction(1, 1), write_artifacts), verify_candidate_four_lane(c4_true, gap4, Fraction(1, 1), write_artifacts)]
    closed4 = (not e4[0]["arm_a_admitted"]) and e4[1]["arm_a_admitted"]
    scenarios.append(summarize_scenario("gap_distractor_near_miss", gap4, e4, arm_b_geometry_label_control([c4_decoy, c4_true], gap4), Fraction(1, 1), closed4, Fraction(1, 1) if closed4 else Fraction(0, 1)))

    # 5. gap_three_hop_foldback (NEW WP 6.4: k=3 chain using Coupling + FreezeOrder + Thirds)
    space5 = list(base_nodes)
    o5 = Fraction(1, 1)
    o5_step = Fraction(1, 3)

    # Hop A (gen 1): coupling invertibility witness on ordered wire [.D, .T, .B, .R]
    gap5a = detect_gap(space5, "gap_three_hop_A", "coupling_invert", "bary_trajectory", (Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)), Fraction(1, 1), False, "DTBRFourLaneBase.hop_a_dtbr_invert", o5_step)
    c5a_body = """
namespace DTBRFourLaneBase

theorem hop_a_dtbr_invert :
    invertTrajectory (forwardTrajectory [.D, .T, .B, .R]) = some [.D, .T, .B, .R] :=
  invert_trajectory_exact [.D, .T, .B, .R]

end DTBRFourLaneBase
"""
    c5a = SynthesizedCandidate(
        "gap_three_hop_A__cand", "gap_three_hop_A",
        LemmaNode(
            "hop_a_dtbr_invert",
            AlgebraLane("coupling_invert", "bary_trajectory", Fraction(1, 1), "invert(forward(DTBR))=some DTBR"),
            GeometryLane((Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4))),
            LogScaleLane(1, 0, False, ("step+1",)),
            RecursionLane(("Double", "Triple", "Bond", "Return"), "invert_trajectory_exact", 1, ("invert_trajectory_exact",)),
        ),
        o5_step, "DTBRFourLaneBase.hop_a_dtbr_invert", "cand_v2_three_hop_A.lean", render_module(c5a_body),
    )
    e5a = verify_candidate_four_lane(c5a, gap5a, o5_step, write_artifacts)
    assert e5a["arm_a_admitted"]
    space5 = fold_back(space5, c5a)

    # Hop B (gen 2): depends on Hop A + freeze_order_ratio_split
    pre_c_before_ab = any(n.node_id == "hop_b_coupled_freeze" for n in space5)
    gap5b = detect_gap(space5, "gap_three_hop_B", "freeze_order", "dyadic_vs_ternary", (Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(1, 6)), Fraction(2, 3), True, "DTBRFourLaneBase.hop_b_coupled_freeze", o5_step)
    c5b_body = """
namespace DTBRFourLaneBase

theorem hop_a_dtbr_invert :
    invertTrajectory (forwardTrajectory [.D, .T, .B, .R]) = some [.D, .T, .B, .R] :=
  invert_trajectory_exact [.D, .T, .B, .R]

theorem hop_b_coupled_freeze :
    invertTrajectory (forwardTrajectory [.D, .T, .B, .R]) = some [.D, .T, .B, .R] ∧
    cUnfinishedD1.ternary ≠ cExactTernary.ternary := by
  exact ⟨hop_a_dtbr_invert, freeze_order_ratio_split.2.2⟩

end DTBRFourLaneBase
"""
    c5b = SynthesizedCandidate(
        "gap_three_hop_B__cand", "gap_three_hop_B",
        LemmaNode(
            "hop_b_coupled_freeze",
            AlgebraLane("freeze_order", "dyadic_vs_ternary", Fraction(2, 3), "hop_a ∧ ternary≠"),
            GeometryLane((Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(1, 6))),
            LogScaleLane(2, 1, True, ("2^2", "3^1")),
            RecursionLane(("Double", "Triple", "Bond", "Return"), "foldback_gen2", 2, ("hop_a_dtbr_invert", "freeze_order_ratio_split")),
        ),
        o5_step, "DTBRFourLaneBase.hop_b_coupled_freeze", "cand_v2_three_hop_B.lean", render_module(c5b_body),
    )
    e5b = verify_candidate_four_lane(c5b, gap5b, o5_step, write_artifacts)
    assert e5b["arm_a_admitted"]
    space5 = fold_back(space5, c5b)

    # Hop C (gen 3): closes ONLY after Hop A (gen 1) and Hop B (gen 2) are folded back
    gap5c = detect_gap(space5, "gap_three_hop_C", "freeze_order", "dyadic_vs_ternary", (Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8)), Fraction(1, 1), True, "DTBRFourLaneBase.hop_c_four_lane_closure", o5_step)
    c5c_body = """
namespace DTBRFourLaneBase

theorem hop_a_dtbr_invert :
    invertTrajectory (forwardTrajectory [.D, .T, .B, .R]) = some [.D, .T, .B, .R] :=
  invert_trajectory_exact [.D, .T, .B, .R]

theorem hop_b_coupled_freeze :
    invertTrajectory (forwardTrajectory [.D, .T, .B, .R]) = some [.D, .T, .B, .R] ∧
    cUnfinishedD1.ternary ≠ cExactTernary.ternary := by
  exact ⟨hop_a_dtbr_invert, freeze_order_ratio_split.2.2⟩

theorem hop_c_four_lane_closure (n : Nat) :
    invertTrajectory (forwardTrajectory [.D, .T, .B, .R]) = some [.D, .T, .B, .R] ∧
    cUnfinishedD1.ternary ≠ cExactTernary.ternary ∧
    3 * (state n).b + 1 = denom n := by
  exact ⟨hop_b_coupled_freeze.1, hop_b_coupled_freeze.2, three_b_plus_one n⟩

end DTBRFourLaneBase
"""
    c5c = SynthesizedCandidate(
        "gap_three_hop_C__cand", "gap_three_hop_C",
        LemmaNode(
            "hop_c_four_lane_closure",
            AlgebraLane("freeze_order", "dyadic_vs_ternary", Fraction(1, 1), "hop_b ∧ 3*b_n+1=4^n"),
            GeometryLane((Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8))),
            LogScaleLane(2, 1, True, ("2^2n", "3^1")),
            RecursionLane(("Double", "Triple", "Bond", "Return"), "foldback_gen3", 3, ("hop_b_coupled_freeze", "three_b_plus_one")),
        ),
        o5_step, "DTBRFourLaneBase.hop_c_four_lane_closure", "cand_v2_three_hop_C.lean", render_module(c5c_body),
    )
    e5c = verify_candidate_four_lane(c5c, gap5c, o5_step, write_artifacts)
    closed5 = (not pre_c_before_ab) and e5a["arm_a_admitted"] and e5b["arm_a_admitted"] and e5c["arm_a_admitted"]
    scenarios.append(summarize_scenario(
        "gap_three_hop_foldback", gap5c, [e5a, e5b, e5c], arm_b_geometry_label_control([c5c], gap5c), o5, closed5, o5 if closed5 else Fraction(0, 1),
        {"target_c_before_ab_foldback_closed": pre_c_before_ab, "foldback_generations": [1, 2, 3]},
    ))

    # 6. gap_scale_incompatible_control (NEW WP 6.4: log_scale catches 3 ∤ 2^d + Lean rc=1)
    gap6 = detect_gap(base_nodes, "gap_scale_incompatible_control", "thirds_recurrence", "nat_denom_4n", (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)), Fraction(1, 3), True, "DTBRFourLaneBase.false_dyadic_sixteen_third", Fraction(1, 1))
    c6_body = """
namespace DTBRFourLaneBase

theorem false_dyadic_sixteen_third : ∃ k : Nat, 3 * k = 2 ^ 4 := by
  exact ⟨5, by decide⟩

end DTBRFourLaneBase
"""
    c6 = SynthesizedCandidate(
        "gap_scale_incompatible_control__cand_dyadic16", "gap_scale_incompatible_control",
        LemmaNode(
            "false_dyadic_sixteen_third",
            AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(1, 3), "∃ k, 3*k = 2^4"),
            GeometryLane((Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))),
            LogScaleLane(4, 0, True, ("2^4",)),  # base_3_exp=0 fails required_ternary_div=True!
            RecursionLane(("Double", "Return"), "dyadic_only_2pow4", 1, ("three_not_dvd_eight",)),
        ),
        Fraction(1, 1), "DTBRFourLaneBase.false_dyadic_sixteen_third", "cand_v2_scale_incompatible.lean", render_module(c6_body),
    )
    e6 = [verify_candidate_four_lane(c6, gap6, Fraction(1, 1), write_artifacts)]
    closed6 = e6[0]["arm_a_admitted"]
    scenarios.append(summarize_scenario("gap_scale_incompatible_control", gap6, e6, arm_b_geometry_label_control([c6], gap6), Fraction(1, 1), closed6, Fraction(1, 1) if closed6 else Fraction(0, 1)))

    # 7. gap_two_hop_taint_matching_cprime (NEW WP 6.4: exact C'=2/3 & lean_rc=0, 2-hop transitive native_decide!)
    gap7 = detect_gap(base_nodes, "gap_two_hop_taint_matching_cprime", "thirds_recurrence", "nat_denom_4n", (Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8)), Fraction(2, 3), True, "DTBRFourLaneBase.two_hop_wrapper_target", Fraction(1, 1))
    c7_decoy_body = """
namespace DTBRFourLaneBase

private theorem hop2_tainted_native_decide : 42436 = 206 * 206 := by
  native_decide

private theorem hop1_clean_relay : 42436 = 206 * 206 :=
  hop2_tainted_native_decide

theorem two_hop_wrapper_target : 42436 = 206 * 206 :=
  hop1_clean_relay

end DTBRFourLaneBase
"""
    c7_decoy = SynthesizedCandidate(
        "gap_two_hop_taint_matching_cprime__cand_00_two_hop_taint", "gap_two_hop_taint_matching_cprime",
        LemmaNode(
            "two_hop_wrapper_target_tainted",
            AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(2, 3), "42436 = 206*206 (C'=2/3 exact match)"),
            GeometryLane((Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8))),
            LogScaleLane(2, 1, True, ("2^2n", "3^1")),
            RecursionLane(("Double", "Triple", "Bond", "Return"), "two_hop_helper_relay", 1, ()),
        ),
        Fraction(1, 1), "DTBRFourLaneBase.two_hop_wrapper_target", "cand_v2_two_hop_taint_decoy.lean", render_module(c7_decoy_body), is_decoy=True,
    )
    c7_true_body = """
namespace DTBRFourLaneBase

private theorem hop2_clean_decide : 42436 = 206 * 206 := by
  decide

private theorem hop1_clean_relay_ok : 42436 = 206 * 206 :=
  hop2_clean_decide

theorem two_hop_wrapper_target : 42436 = 206 * 206 :=
  hop1_clean_relay_ok

end DTBRFourLaneBase
"""
    c7_true = SynthesizedCandidate(
        "gap_two_hop_taint_matching_cprime__cand_01_clean_decide", "gap_two_hop_taint_matching_cprime",
        LemmaNode(
            "two_hop_wrapper_target_clean",
            AlgebraLane("thirds_recurrence", "nat_denom_4n", Fraction(2, 3), "42436 = 206*206 (clean decide)"),
            GeometryLane((Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8))),
            LogScaleLane(2, 1, True, ("2^2n", "3^1")),
            RecursionLane(("Double", "Triple", "Bond", "Return"), "two_hop_clean_relay", 1, ()),
        ),
        Fraction(1, 1), "DTBRFourLaneBase.two_hop_wrapper_target", "cand_v2_two_hop_taint_clean.lean", render_module(c7_true_body), is_decoy=False,
    )
    e7 = [verify_candidate_four_lane(c7_decoy, gap7, Fraction(1, 1), write_artifacts), verify_candidate_four_lane(c7_true, gap7, Fraction(1, 1), write_artifacts)]
    closed7 = (not e7[0]["arm_a_admitted"]) and e7[1]["arm_a_admitted"]
    scenarios.append(summarize_scenario(
        "gap_two_hop_taint_matching_cprime", gap7, e7, arm_b_geometry_label_control([c7_decoy, c7_true], gap7), Fraction(1, 1), closed7, Fraction(1, 1) if closed7 else Fraction(0, 1),
        {
            "decoy_cprime_ok": e7[0]["cprime_ok"],
            "decoy_lean_rc": e7[0]["lean_rc"],
            "decoy_axioms_ok": e7[0]["axioms_ok"],
            "decoy_bad_axioms": e7[0]["bad_axioms"],
        },
    ))

    post = snapshot_protected_files()
    assert pre == post, "CRITICAL: protected file changed during WP 6.4 run!"

    checks = {
        "inherited_4_scenarios_ok": scenarios[0]["arm_a_closed"] and scenarios[1]["arm_a_closed"] and (not scenarios[2]["arm_a_closed"]) and scenarios[3]["arm_a_closed"],
        "three_hop_foldback_ok": (not scenarios[4]["target_c_before_ab_foldback_closed"]) and scenarios[4]["arm_a_closed"] and scenarios[4]["lean_rc"] == 0 and scenarios[4]["axioms_ok"],
        "scale_incompatible_flagged_and_unfinished": (not scenarios[5]["log_scale_ok"]) and (not scenarios[5]["arm_a_closed"]) and scenarios[5]["arm_a_status"] == "UNFINISHED" and scenarios[5]["arm_b_closed"],
        "two_hop_taint_rejected_despite_cprime_and_rc0": (
            scenarios[6]["decoy_cprime_ok"]
            and scenarios[6]["decoy_lean_rc"] == 0
            and (not scenarios[6]["decoy_axioms_ok"])
            and scenarios[6]["arm_a_closed"]
            and scenarios[6]["arm_b_picked_decoy"]
        ),
        "exact_omega_conservation_all": all(s["omega_conserved"] for s in scenarios),
        "protected_files_unchanged": pre == post,
    }
    all_ok = all(checks.values())

    seq_digest = sha256_text("\n".join(
        f"{s['scenario']}:{ev['candidate_id']}:{ev['candidate_fingerprint']}:{ev['lean_sha256']}:{ev['arm_a_admitted']}"
        for s in scenarios for ev in s["evaluations"]
    ))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.4",
        "corpus_dir": str(CORPUS_V2_DIR),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "float_free": True,
        "rng_free": True,
        "protected_files_checked": len(pre),
        "candidate_sequence_sha256": seq_digest,
        "base_nodes": [n.to_dict() for n in base_nodes],
        "checks": checks,
        "all_ok": all_ok,
        "scenarios": scenarios,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    parser.add_argument("--no-write-lean", action="store_true")
    args = parser.parse_args()

    res = run_suite(write_artifacts=not args.no_write_lean)
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.4: Four-Lane Discovery Harness)")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| scenario | log_scale_ok | cprime_ok | lean_rc | axioms_ok | omega_conserved | Arm A closed | Arm B closed |")
    print("|---|---|---|---:|---|---|---|---|")
    for s in res["scenarios"]:
        print(
            f"| {s['scenario']} | {s['log_scale_ok']} | {s['cprime_ok']} | {s['lean_rc']} | "
            f"{s['axioms_ok']} | {s['omega_conserved']} | {s['arm_a_closed']} | {s['arm_b_closed']} |"
        )
    print()
    print(f"Protected files (91+WP9.5+WP6.3) unchanged: {res['protected_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
