#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (Work Package 6.9):
Real Gap 2: Coupling `invert_trajectory_exact` with `ofThirdsState n` for all n >= 1
+ Order-2 Falsification Controls (`¬ OmegaConserved`, `¬ IsInversePair`).

Strict invariants:
  - Python stdlib + fractions.Fraction only (zero floats, zero RNG/sampling)
  - Read-only against all 171 locked files in GLOBAL-MANIFEST-171.json + 3 WP 9.8 runners (174 total)
  - Live Lean 4.37.1 verification with strict #print axioms allowlist
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST_171_PATH = HERE / "GLOBAL-MANIFEST-171.json"
CORPUS_V2_REAL = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_real_gap_v2")
RECEIPTS_OUT = HERE / "dtbr_wp69_coupling_bridge_receipts.json"
LEAN_BIN = pathlib.Path("/home/nb11bdev/.elan/bin/lean")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
WP98_FILES = ("GLOBAL-MANIFEST-171.json", "verify_all_171.py", "Makefile.all171")

AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOMS_RE = re.compile(r"does not depend on any axioms")


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def snapshot_locked_174() -> dict[str, str]:
    manifest = json.loads(MANIFEST_171_PATH.read_text(encoding="utf-8"))
    snaps: dict[str, str] = {}
    for entry in manifest["files"]:
        p = pathlib.Path(entry["path"])
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise AssertionError(f"Locked 171-file mismatch: {p}")
        snaps[str(p)] = h
    for name in WP98_FILES:
        p = HERE / name
        snaps[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
    return snaps


def lean_verify(lean_path: pathlib.Path, source: str, theorem_fqn: str) -> dict:
    lean_cmd = str(LEAN_BIN) if LEAN_BIN.is_file() else "lean"
    r_file = subprocess.run(
        [lean_cmd, str(lean_path)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=30,
    )
    probe = source + f"\n#print axioms {theorem_fqn}\n"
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
    return {
        "lean_rc": r_file.returncode,
        "axioms": axioms,
        "bad_axioms": bad_axioms,
        "axioms_ok": axioms_ok,
    }


def write_and_verify_coupling_bridge() -> dict:
    src = """/-!
# SHADOWS-SPACE-001 (WP 6.9) — Coupling `invert_trajectory_exact` with `ofThirdsState n`

Standalone, Mathlib-free Lean 4.37.1 proof showing:
  1. `wireOfDepth n = List.replicate (2 * n) .D` round-trips cleanly through
     `invertTrajectory (forwardTrajectory (wireOfDepth n)) = some (wireOfDepth n)`.
  2. Distinct depths `m ≠ n` always yield distinct ordered wires AND distinct
     `forwardTrajectory` readouts (`coupling_separates_all_depths`).
  3. By contrast, `ratioTwoToOne` collapses ALL depths `m, n ≥ 1` into the same
     fiber (`no_depth_from_ratio_all_depths`).
-/

namespace DTBRRealGapV2

structure State where
  a : Nat
  b : Nat
  u : Nat
  deriving DecidableEq, Repr

def denom (n : Nat) : Nat := 4 ^ n

def step (s : State) : State :=
  { a := 4 * s.a + 2 * s.u
    b := 4 * s.b + s.u
    u := s.u }

def state : Nat → State
  | 0 => { a := 0, b := 0, u := 1 }
  | n + 1 => step (state n)

theorem unfinished_eq_one (n : Nat) : (state n).u = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [state, step] using ih

theorem a_eq_two_b (n : Nat) : (state n).a = 2 * (state n).b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [state, step, ih]
    omega

theorem b_pos_of_pos (n : Nat) (hn : 1 ≤ n) : 0 < (state n).b := by
  cases n with
  | zero => omega
  | succ k => simp [state, step, unfinished_eq_one]

structure Weight3 where
  wa : Nat
  wb : Nat
  wc : Nat
  den : Nat
  deriving DecidableEq, Repr

def ratioTwoToOne (w : Weight3) : Prop := 0 < w.wb ∧ w.wa = 2 * w.wb

def ofThirdsState (n : Nat) : Weight3 :=
  ⟨(state n).a, (state n).b, (state n).u, denom n⟩

inductive Op where
  | D | T | B | R
  deriving DecidableEq, Repr, BEq

structure Vec4 where
  d : Int
  t : Int
  b : Int
  r : Int
  deriving DecidableEq, Repr, BEq

namespace Vec4

def zero : Vec4 := ⟨0, 0, 0, 0⟩
def add (u v : Vec4) : Vec4 := ⟨u.d + v.d, u.t + v.t, u.b + v.b, u.r + v.r⟩
def sub (u v : Vec4) : Vec4 := ⟨u.d - v.d, u.t - v.t, u.b - v.b, u.r - v.r⟩

def basis : Op → Vec4
  | .D => ⟨1, 0, 0, 0⟩
  | .T => ⟨0, 1, 0, 0⟩
  | .B => ⟨0, 0, 1, 0⟩
  | .R => ⟨0, 0, 0, 1⟩

def unbasis : Vec4 → Option Op
  | ⟨1, 0, 0, 0⟩ => some .D
  | ⟨0, 1, 0, 0⟩ => some .T
  | ⟨0, 0, 1, 0⟩ => some .B
  | ⟨0, 0, 0, 1⟩ => some .R
  | _ => none

theorem sub_add_cancel_left (u v : Vec4) : sub (add u v) u = v := by
  cases u; cases v
  simp [add, sub]
  omega

theorem unbasis_basis (a : Op) : unbasis (basis a) = some a := by
  cases a <;> rfl

end Vec4

structure BaryPoint where
  step : Nat
  scaled : Vec4
  deriving DecidableEq, Repr, BEq

def originBary : BaryPoint := { step := 0, scaled := Vec4.zero }

def stepBary (prev : BaryPoint) (a : Op) : BaryPoint :=
  { step := prev.step + 1, scaled := Vec4.add prev.scaled (Vec4.basis a) }

def forwardTrajectoryFrom (prev : BaryPoint) : List Op → List BaryPoint
  | [] => []
  | a :: rest =>
    let nxt := stepBary prev a
    nxt :: forwardTrajectoryFrom nxt rest

def forwardTrajectory (w : List Op) : List BaryPoint :=
  forwardTrajectoryFrom originBary w

def invertTrajectoryFrom (prev : BaryPoint) : List BaryPoint → Option (List Op)
  | [] => some []
  | cur :: rest =>
    if cur.step = prev.step + 1 then
      match Vec4.unbasis (Vec4.sub cur.scaled prev.scaled) with
      | some a =>
        match invertTrajectoryFrom cur rest with
        | some ops => some (a :: ops)
        | none => none
      | none => none
    else
      none

def invertTrajectory (traj : List BaryPoint) : Option (List Op) :=
  invertTrajectoryFrom originBary traj

theorem invertTrajectoryFrom_forwardTrajectoryFrom (prev : BaryPoint) (w : List Op) :
    invertTrajectoryFrom prev (forwardTrajectoryFrom prev w) = some w := by
  induction w generalizing prev with
  | nil => rfl
  | cons a rest ih =>
    simp [forwardTrajectoryFrom, invertTrajectoryFrom, stepBary,
          Vec4.sub_add_cancel_left, Vec4.unbasis_basis, ih]

theorem invert_trajectory_exact (w : List Op) :
    invertTrajectory (forwardTrajectory w) = some w :=
  invertTrajectoryFrom_forwardTrajectoryFrom originBary w

/-- Canonical ordered wire history for depth `n` (dyadic exponent `2 * n`). -/
def wireOfDepth (n : Nat) : List Op :=
  List.replicate (2 * n) .D

/-- Exact trajectory round-trip for every depth `n`. -/
theorem invert_wire_of_depth_exact (n : Nat) :
    invertTrajectory (forwardTrajectory (wireOfDepth n)) = some (wireOfDepth n) :=
  invert_trajectory_exact (wireOfDepth n)

/-- Length of `forwardTrajectory (wireOfDepth n)` equals exact dyadic exponent `2 * n`. -/
theorem wire_of_depth_length (n : Nat) :
    (wireOfDepth n).length = 2 * n := by
  simp [wireOfDepth]

/-- Coupling strictly separates every pair of distinct depths `m ≠ n`. -/
theorem coupling_separates_all_depths (m n : Nat) (hmn : m ≠ n) :
    wireOfDepth m ≠ wireOfDepth n ∧
    forwardTrajectory (wireOfDepth m) ≠ forwardTrajectory (wireOfDepth n) := by
  have hw : wireOfDepth m ≠ wireOfDepth n := by
    intro heq
    have hl := congrArg List.length heq
    rw [wire_of_depth_length, wire_of_depth_length] at hl
    omega
  refine ⟨hw, ?_⟩
  intro htraj
  have hi := congrArg invertTrajectory htraj
  rw [invert_wire_of_depth_exact, invert_wire_of_depth_exact] at hi
  exact hw (Option.some.inj hi)

/-- By contrast, `ratioTwoToOne` collapses ALL finite depths `m, n ≥ 1`. -/
theorem no_depth_from_ratio_all_depths (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Prop → Bool) :
    f (ratioTwoToOne (ofThirdsState m)) = f (ratioTwoToOne (ofThirdsState n)) := by
  have h1 : ratioTwoToOne (ofThirdsState m) := ⟨b_pos_of_pos m hm, a_eq_two_b m⟩
  have h2 : ratioTwoToOne (ofThirdsState n) := ⟨b_pos_of_pos n hn, a_eq_two_b n⟩
  have heq : ratioTwoToOne (ofThirdsState m) = ratioTwoToOne (ofThirdsState n) :=
    propext ⟨fun _ => h2, fun _ => h1⟩
  rw [heq]

end DTBRRealGapV2
"""
    p = CORPUS_V2_REAL / "coupling_bridge_all_depths.lean"
    p.write_text(src, encoding="utf-8")

    thms = [
        "DTBRRealGapV2.invert_wire_of_depth_exact",
        "DTBRRealGapV2.coupling_separates_all_depths",
        "DTBRRealGapV2.no_depth_from_ratio_all_depths",
    ]
    checks = {t: lean_verify(p, src, t) for t in thms}
    all_ok = all(v["lean_rc"] == 0 and v["axioms_ok"] for v in checks.values())
    return {
        "lean_file": str(p),
        "lean_sha256": sha256_text(src),
        "theorems": checks,
        "gap_type": "BRIDGE_GAP",
        "operator_order": 1,
        "status": "CLOSED_AND_FOLDED_BACK" if all_ok else "UNFINISHED",
        "all_ok": all_ok,
    }


def write_and_verify_order2_falsifications() -> dict:
    base = """namespace DTBROrder2Falsify

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def zero : Q := ⟨0, 1, by decide⟩
def one  : Q := ⟨1, 1, by decide⟩
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)
end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr

abbrev DTBROp := BaryState → BaryState

def StateEqv (a b : BaryState) : Prop :=
  Q.eqv a.w0 b.w0 ∧ Q.eqv a.w1 b.w1 ∧
  Q.eqv a.w2 b.w2 ∧ Q.eqv a.w3 b.w3

def Omega (s : BaryState) : Q :=
  Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)

def IsInversePair (g gInv : DTBROp) : Prop :=
  (∀ s : BaryState, StateEqv (gInv (g s)) s) ∧
  (∀ s : BaryState, StateEqv (g (gInv s)) s)

def OmegaConserved (f : DTBROp) : Prop :=
  ∀ s : BaryState, Q.eqv (Omega (f s)) (Omega s)

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩
def e1 : BaryState := ⟨Q.zero, Q.one, Q.zero, Q.zero⟩

/-- Non-conserving operator: adds 1 unit to lane w0. -/
def leakyOp (s : BaryState) : BaryState :=
  { s with w0 := Q.add s.w0 Q.one }

/-- Non-invertible collapsing operator: discards state and returns e0. -/
def collapseOp (_s : BaryState) : BaryState := e0
"""

    refute_src = base + """
theorem leakyOp_not_omega_conserved : ¬ OmegaConserved leakyOp := by
  intro h
  have h0 := h e0
  simp [Omega, leakyOp, e0, Q.add, Q.one, Q.zero, Q.eqv] at h0

theorem collapseOp_not_inverse_pair : ¬ IsInversePair collapseOp collapseOp := by
  intro h
  have h1 := (h.1 e1).1
  simp [collapseOp, e0, e1, Q.one, Q.zero, Q.eqv] at h1

end DTBROrder2Falsify
"""
    false_omega_src = base + """
theorem bad_leaky_conserved : OmegaConserved leakyOp := by
  intro s; rfl

end DTBROrder2Falsify
"""
    false_inv_src = base + """
theorem bad_collapse_inverse : IsInversePair collapseOp collapseOp := by
  constructor <;> intro s <;> exact ⟨rfl, rfl, rfl, rfl⟩

end DTBROrder2Falsify
"""
    p_refute = CORPUS_V2_REAL / "order2_refutations.lean"
    p_bad_o = CORPUS_V2_REAL / "cand_bad_leaky_omega.lean"
    p_bad_i = CORPUS_V2_REAL / "cand_bad_collapse_inverse.lean"
    p_refute.write_text(refute_src, encoding="utf-8")
    p_bad_o.write_text(false_omega_src, encoding="utf-8")
    p_bad_i.write_text(false_inv_src, encoding="utf-8")

    v_r1 = lean_verify(p_refute, refute_src, "DTBROrder2Falsify.leakyOp_not_omega_conserved")
    v_r2 = lean_verify(p_refute, refute_src, "DTBROrder2Falsify.collapseOp_not_inverse_pair")
    v_bo = lean_verify(p_bad_o, false_omega_src, "DTBROrder2Falsify.bad_leaky_conserved")
    v_bi = lean_verify(p_bad_i, false_inv_src, "DTBROrder2Falsify.bad_collapse_inverse")

    ok = (
        v_r1["lean_rc"] == 0 and v_r1["axioms_ok"]
        and v_r2["lean_rc"] == 0 and v_r2["axioms_ok"]
        and v_bo["lean_rc"] != 0
        and v_bi["lean_rc"] != 0
    )
    return {
        "refutations_file": str(p_refute),
        "refutations_sha256": sha256_text(refute_src),
        "leakyOp_not_omega_conserved": v_r1,
        "collapseOp_not_inverse_pair": v_r2,
        "bad_leaky_conserved_claim": {"lean_file": str(p_bad_o), "lean_sha256": sha256_text(false_omega_src), **v_bo},
        "bad_collapse_inverse_claim": {"lean_file": str(p_bad_i), "lean_sha256": sha256_text(false_inv_src), **v_bi},
        "all_ok": ok,
    }


def run_suite() -> dict:
    pre = snapshot_locked_174()
    CORPUS_V2_REAL.mkdir(parents=True, exist_ok=True)

    coupling = write_and_verify_coupling_bridge()
    falsify = write_and_verify_order2_falsifications()

    post = snapshot_locked_174()
    assert pre == post, "CRITICAL: a locked file changed during WP 6.9 run!"

    all_ok = coupling["all_ok"] and falsify["all_ok"] and (pre == post)
    seq_digest = sha256_text("\n".join([
        f"coupling:{coupling['lean_sha256']}:{coupling['all_ok']}",
        f"refutations:{falsify['refutations_sha256']}:{falsify['all_ok']}",
        f"bad_omega:{falsify['bad_leaky_conserved_claim']['lean_sha256']}:{falsify['bad_leaky_conserved_claim']['lean_rc']}",
        f"bad_inv:{falsify['bad_collapse_inverse_claim']['lean_sha256']}:{falsify['bad_collapse_inverse_claim']['lean_rc']}",
    ]))

    return {
        "ticket": "SHADOWS-SPACE-001-WP6.9",
        "corpus_dir": str(CORPUS_V2_REAL),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "float_free": True,
        "rng_free": True,
        "omega_before": "1/1",
        "omega_resolved": "1/1" if all_ok else "0/1",
        "omega_unfinished": "0/1" if all_ok else "1/1",
        "omega_conserved": True,
        "locked_files_checked": len(pre),
        "candidate_sequence_sha256": seq_digest,
        "coupling_bridge": coupling,
        "order2_falsifications": falsify,
        "all_ok": all_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-json", type=pathlib.Path, default=RECEIPTS_OUT)
    args = parser.parse_args()

    res = run_suite()
    args.output_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print("SHADOWS-SPACE-001 (Work Package 6.9: Coupling Bridge + Order-2 Falsifications)")
    print(f"Candidate sequence SHA-256: {res['candidate_sequence_sha256']}")
    print()
    print("| check | lean_rc | axioms_ok | expected |")
    print("|---|---:|---|---|")
    for k, v in res["coupling_bridge"]["theorems"].items():
        print(f"| {k} | {v['lean_rc']} | {v['axioms_ok']} | admitted |")
    f = res["order2_falsifications"]
    print(f"| leakyOp_not_omega_conserved | {f['leakyOp_not_omega_conserved']['lean_rc']} | {f['leakyOp_not_omega_conserved']['axioms_ok']} | admitted (refutation) |")
    print(f"| collapseOp_not_inverse_pair | {f['collapseOp_not_inverse_pair']['lean_rc']} | {f['collapseOp_not_inverse_pair']['axioms_ok']} | admitted (refutation) |")
    print(f"| bad_leaky_conserved | {f['bad_leaky_conserved_claim']['lean_rc']} | {f['bad_leaky_conserved_claim']['axioms_ok']} | rejected (rc!=0) |")
    print(f"| bad_collapse_inverse | {f['bad_collapse_inverse_claim']['lean_rc']} | {f['bad_collapse_inverse_claim']['axioms_ok']} | rejected (rc!=0) |")
    print()
    print(f"Protected files (171+WP9.8) unchanged: {res['locked_files_checked']}")
    print(f"All checks passed: {res['all_ok']}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
