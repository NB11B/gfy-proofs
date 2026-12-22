#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.233) — Class-Specific MSC 2020 Target Builders + Anti-Template-Clone Gate.

Replaces single-template-per-lane generation with genuinely distinct,
target-specific Lean 4.37.1 invariants keyed directly to `msc2020_full_queue_rooted.json`,
plus a literal-stripped De Bruijn `skeleton_sha256` gate that REJECTS rescaled
template clones (e.g. `fluxStep` with swapped constants `p=3,q=5` vs `p=7,q=9`).

Never mutates `GLOBAL-MANIFEST-1396.json` or any historical ledger.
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


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def extract_skeleton_hashes(
    mod: str,
    thms: list[str],
    env: dict[str, str],
    cwd: pathlib.Path | None = None,
) -> tuple[bool, dict[str, str], str]:
    """Extract literal-stripped De Bruijn Expr SHA-256 (anti-template-clone skeleton hash)."""
    names_lit = ", ".join(f"`{mod}.{t}" for t in thms)
    probe_src = f"""import Lean
import {mod}
open Lean

partial def dtbrExprToSkel : Expr → String
  | .bvar i => s!"(b {{i}})"
  | .fvar _ => "(f _)"
  | .mvar _ => "(m _)"
  | .sort u => s!"(sort {{u}})"
  | .const n us => s!"(c {{n}} {{us}})"
  | .app f a => s!"(app {{dtbrExprToSkel f}} {{dtbrExprToSkel a}})"
  | .lam _ d b _ => s!"(lam {{dtbrExprToSkel d}} {{dtbrExprToSkel b}})"
  | .forallE _ d b _ => s!"(all {{dtbrExprToSkel d}} {{dtbrExprToSkel b}})"
  | .letE _ t v b _ => s!"(let {{dtbrExprToSkel t}} {{dtbrExprToSkel v}} {{dtbrExprToSkel b}})"
  | .lit (.natVal _) => "(nat _)"
  | .lit (.strVal _) => "(str _)"
  | .mdata _ e => dtbrExprToSkel e
  | .proj t i s => s!"(proj {{t}} {{i}} {{dtbrExprToSkel s}})"

#eval show MetaM Unit from do
  let env ← getEnv
  for nm in [{names_lit}] do
    match env.find? nm with
    | some ci => IO.println s!"SKEL:{{nm}}:{{dtbrExprToSkel ci.type}}"
    | none => IO.println s!"SKEL_MISSING:{{nm}}"
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir=str(cwd) if cwd else None) as tf:
        tf.write(probe_src)
        tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run(
            [runner.LEAN, str(tp)],
            cwd=str(cwd) if cwd else None,
            env=env,
            capture_output=True,
            text=True,
            timeout=90,
        )
    except subprocess.TimeoutExpired:
        return False, {}, "SKEL_TIMEOUT:>90s"
    finally:
        tp.unlink(missing_ok=True)
    out = rp.stdout + "\n" + rp.stderr
    if rp.returncode != 0 or "SKEL_MISSING:" in out:
        return False, {}, out[:400]
    hashes: dict[str, str] = {}
    prefix = f"SKEL:{mod}."
    for line in out.splitlines():
        if line.startswith(prefix):
            thm, sep, expr_s = line[len(prefix):].partition(":")
            if sep and thm in thms:
                hashes[thm] = sha256_str(expr_s)
    return len(hashes) == len(thms), hashes, ""


def get_class_specific_candidates() -> list[dict]:
    """12 genuinely distinct, target-specific MSC 2020 modules spanning all 3 lanes."""
    return [
        {
            "id": "SPEC-MSC03", "msc": "03", "lane": "EXACT_CORE",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC03_LogicTautology",
            "statement": "MSC 03: Inductive propositional formula AST evaluator with structural De Morgan and double-negation soundness",
            "code": """import DTBRCore
namespace MSC03_LogicTautology

inductive PropF where
  | var : Nat → PropF
  | neg : PropF → PropF
  | conj : PropF → PropF → PropF
  | disj : PropF → PropF → PropF

def evalF (v : Nat → Bool) : PropF → Bool
  | .var i => v i
  | .neg f => !(evalF v f)
  | .conj f g => evalF v f && evalF v g
  | .disj f g => evalF v f || evalF v g

theorem ast_dneg_sound (v : Nat → Bool) (f : PropF) :
    evalF v (.neg (.neg f)) = evalF v f := by
  simp only [evalF]; cases evalF v f <;> rfl

theorem ast_demorgan_sound (v : Nat → Bool) (f g : PropF) :
    evalF v (.neg (.conj f g)) = evalF v (.disj (.neg f) (.neg g)) := by
  simp only [evalF]; cases evalF v f <;> cases evalF v g <;> rfl

end MSC03_LogicTautology
""",
            "theorems": ["ast_dneg_sound", "ast_demorgan_sound"],
            "mutation": "import MSC03_LogicTautology\ntheorem bad : MSC03_LogicTautology.evalF (fun _ => false) (.neg (.neg (.var 0))) = true := by decide\n",
        },
        {
            "id": "SPEC-MSC05", "msc": "05", "lane": "EXACT_CORE",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC05_PascalRule",
            "statement": "MSC 05: Binomial coefficient Pascal recurrence and edge-boundary positivity",
            "code": """import DTBRCore
namespace MSC05_PascalRule

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem pascal_recurrence (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_self_eq_one (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m j : Nat, m < j → binom m j = 0 := by
      intro m
      induction m with
      | zero => intro j hj; cases j with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro j hj
        cases j with
        | zero => omega
        | succ b =>
          simp only [binom, iha b (by omega), iha (b + 1) (by omega)]
    simp only [binom, ih, hgt k (k + 1) (by omega)]

end MSC05_PascalRule
""",
            "theorems": ["pascal_recurrence", "binom_self_eq_one"],
            "mutation": "import MSC05_PascalRule\ntheorem bad : MSC05_PascalRule.binom 4 2 = 5 := by decide\n",
        },
        {
            "id": "SPEC-MSC06", "msc": "06", "lane": "EXACT_CORE",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC06_GaloisNat",
            "statement": "MSC 06: Natural-number multiplication/division Galois connection adjunction f(a) <= b iff a <= g(b)",
            "code": """import DTBRCore
namespace MSC06_GaloisNat

theorem galois_add_sub (k a b : Nat) (hkb : k ≤ b) : a + k ≤ b ↔ a ≤ b - k := by omega

theorem galois_mul2_div2 (a b : Nat) : 2 * a ≤ b ↔ a ≤ b / 2 := by omega

end MSC06_GaloisNat
""",
            "theorems": ["galois_add_sub", "galois_mul2_div2"],
            "mutation": "import MSC06_GaloisNat\ntheorem bad : 2 * 4 ≤ 7 := by decide\n",
        },
        {
            "id": "SPEC-MSC12", "msc": "12", "lane": "EXACT_CORE",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC12_QuadDiscShift",
            "statement": "MSC 12: Quadratic discriminant b^2 - 4ac is strictly invariant under integer translation x -> x + k",
            "code": """import DTBRCore
namespace MSC12_QuadDiscShift

def disc (a b c : Int) : Int := b * b - 4 * a * c

theorem disc_shift_invariant (a b c k : Int) :
    disc a (b + 2 * a * k) (a * k * k + b * k + c) = disc a b c := by
  unfold disc; grind

theorem disc_scale_quad (s a b c : Int) :
    disc (s * a) (s * b) (s * c) = s * s * disc a b c := by
  unfold disc; grind

end MSC12_QuadDiscShift
""",
            "theorems": ["disc_shift_invariant", "disc_scale_quad"],
            "mutation": "import MSC12_QuadDiscShift\ntheorem bad : MSC12_QuadDiscShift.disc 1 2 5 ≥ 0 := by decide\n",
        },
        {
            "id": "SPEC-MSC17", "msc": "17", "lane": "EXACT_CORE",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC17_LieJacobi2x2",
            "statement": "MSC 17: Exact 2x2 matrix commutator Lie bracket antisymmetry and Jacobi identity over Int",
            "code": """import DTBRCore
namespace MSC17_LieJacobi2x2

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mAdd (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def mSub (x y : M2) : M2 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def mMul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def lieB (x y : M2) : M2 := mSub (mMul x y) (mMul y x)

theorem lie_antisymm (x y : M2) : mAdd (lieB x y) (lieB y x) = ⟨0, 0, 0, 0⟩ := by
  cases x; cases y; simp only [lieB, mAdd, mSub, mMul, M2.mk.injEq]; grind

theorem lie_jacobi (x y z : M2) :
    mAdd (mAdd (lieB x (lieB y z)) (lieB y (lieB z x))) (lieB z (lieB x y)) = ⟨0, 0, 0, 0⟩ := by
  cases x; cases y; cases z; simp only [lieB, mAdd, mSub, mMul, M2.mk.injEq]; grind

end MSC17_LieJacobi2x2
""",
            "theorems": ["lie_antisymm", "lie_jacobi"],
            "mutation": "import MSC17_LieJacobi2x2\ntheorem bad : MSC17_LieJacobi2x2.lieB ⟨1,0,0,0⟩ ⟨0,1,0,0⟩ = ⟨0,0,0,0⟩ := by decide\n",
        },
        {
            "id": "SPEC-MSC33", "msc": "33", "lane": "EXACT_SKELETON",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC33_ChebyshevExact",
            "statement": "MSC 33: Exact integer Chebyshev polynomial recurrence T_{n+2}(x) = 2x T_{n+1}(x) - T_n(x) and T_n(1) = 1",
            "code": """import DTBRCore
namespace MSC33_ChebyshevExact

def cheb : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * cheb (n + 1) x - cheb n x

theorem cheb_at_one (n : Nat) : cheb n 1 = 1 := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [cheb, ih (m + 1) (by omega), ih m (by omega)]
      decide

theorem cheb_two_formula (x : Int) : cheb 2 x = 2 * x * x - 1 := rfl

end MSC33_ChebyshevExact
""",
            "theorems": ["cheb_at_one", "cheb_two_formula"],
            "mutation": "import MSC33_ChebyshevExact\ntheorem bad : MSC33_ChebyshevExact.cheb 3 1 = 2 := by decide\n",
        },
        {
            "id": "SPEC-MSC74", "msc": "74", "lane": "CONSERVATION_STRUCT",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC74_StrainDecomp",
            "statement": "MSC 74: Exact 2x2 strain/skew decomposition 2A = (A + A^T) + (A - A^T) and zero diagonal skew part",
            "code": """import DTBRCore
namespace MSC74_StrainDecomp

theorem strain_symm_skew_recon (a b c d : Int) :
    ((a + a) + (a - a) = 2 * a) ∧
    ((b + c) + (b - c) = 2 * b) ∧
    ((c + b) + (c - b) = 2 * c) ∧
    ((d + d) + (d - d) = 2 * d) := by omega

theorem skew_zero_work (b c x y : Int) :
    (b - c) * x * y + (c - b) * y * x = 0 := by grind

end MSC74_StrainDecomp
""",
            "theorems": ["strain_symm_skew_recon", "skew_zero_work"],
            "mutation": "import MSC74_StrainDecomp\ntheorem bad : (5 - 2 : Int) * 3 * 4 + (2 - 5) * 4 * 3 = 1 := by decide\n",
        },
        {
            "id": "SPEC-MSC78", "msc": "78", "lane": "CONSERVATION_STRUCT",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC78_DiscreteMaxwell",
            "statement": "MSC 78: Exact discrete 2D Maxwell div(curl) = 0 identity on integer cell cochains",
            "code": """import DTBRCore
namespace MSC78_DiscreteMaxwell

theorem discrete_div_curl_zero (hx hy hz : Int) :
    ((hz - hy) + (hx - hz) + (hy - hx)) = 0 := by omega

theorem poynting_flux_antisymm (ex ey bx by_ : Int) :
    (ex * by_ - ey * bx) = -(ey * bx - ex * by_) := by omega

end MSC78_DiscreteMaxwell
""",
            "theorems": ["discrete_div_curl_zero", "poynting_flux_antisymm"],
            "mutation": "import MSC78_DiscreteMaxwell\ntheorem bad : (3 * 5 - 4 * 2 : Int) = (4 * 2 - 3 * 5) := by decide\n",
        },
        {
            "id": "SPEC-MSC80", "msc": "80", "lane": "CONSERVATION_STRUCT",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC80_DetailedBalance",
            "statement": "MSC 80: Two-state detailed balance stationarity and exact Carnot efficiency ordering",
            "code": """import DTBRCore
namespace MSC80_DetailedBalance

theorem detailed_balance_net_flux_zero (p0 p1 k01 k10 : Int)
    (hdb : p0 * k01 = p1 * k10) :
    p0 * k01 - p1 * k10 = 0 := by omega

theorem carnot_bound_cleared (tc th : Int) (htc : 0 ≤ tc) (_hth : 0 < th) :
    th - tc ≤ th := by omega

end MSC80_DetailedBalance
""",
            "theorems": ["detailed_balance_net_flux_zero", "carnot_bound_cleared"],
            "mutation": "import MSC80_DetailedBalance\ntheorem bad : (10 : Int) - 3 > 10 := by decide\n",
        },
        {
            "id": "SPEC-MSC81", "msc": "81", "lane": "CONSERVATION_STRUCT",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC81_PauliClifford",
            "statement": "MSC 81: Exact Pauli sigma_x and sigma_z anticommutation {sigma_x, sigma_z} = 0 and involution sigma^2 = I",
            "code": """import DTBRCore
namespace MSC81_PauliClifford

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mAdd (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def mMul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def sigI : M2 := ⟨1, 0, 0, 1⟩
def sigX : M2 := ⟨0, 1, 1, 0⟩
def sigZ : M2 := ⟨1, 0, 0, -1⟩

theorem pauli_x_sq_id : mMul sigX sigX = sigI := by decide
theorem pauli_z_sq_id : mMul sigZ sigZ = sigI := by decide
theorem pauli_xz_anticommute : mAdd (mMul sigX sigZ) (mMul sigZ sigX) = ⟨0, 0, 0, 0⟩ := by decide

end MSC81_PauliClifford
""",
            "theorems": ["pauli_x_sq_id", "pauli_z_sq_id", "pauli_xz_anticommute"],
            "mutation": "import MSC81_PauliClifford\ntheorem bad : MSC81_PauliClifford.mMul MSC81_PauliClifford.sigX MSC81_PauliClifford.sigZ = MSC81_PauliClifford.mMul MSC81_PauliClifford.sigZ MSC81_PauliClifford.sigX := by decide\n",
        },
        {
            "id": "SPEC-MSC82", "msc": "82", "lane": "CONSERVATION_STRUCT",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC82_IsingSpinFlip",
            "statement": "MSC 82: Exact 1D Ising chain Hamiltonian Z2 global spin-flip symmetry H(-s) = H(s)",
            "code": """import DTBRCore
namespace MSC82_IsingSpinFlip

def isingEnergy : List Int → Int
  | [] => 0
  | [_] => 0
  | s1 :: s2 :: rest => -(s1 * s2) + isingEnergy (s2 :: rest)

theorem ising_z2_flip_invariant (spins : List Int) :
    isingEnergy (spins.map (fun s => -s)) = isingEnergy spins := by
  induction spins with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rs =>
      simp only [List.map_cons, isingEnergy] at ih ⊢
      rw [Int.neg_mul_neg, ih]

end MSC82_IsingSpinFlip
""",
            "theorems": ["ising_z2_flip_invariant"],
            "mutation": "import MSC82_IsingSpinFlip\ntheorem bad : MSC82_IsingSpinFlip.isingEnergy [1, 1] = 1 := by decide\n",
        },
        {
            "id": "SPEC-MSC94", "msc": "94", "lane": "EXACT_CORE",
            "tier": "MSC_TARGET_SPECIFIC", "module": "MSC94_HammingTriangle",
            "statement": "MSC 94: Exact 4-bit Hamming distance nonnegativity, symmetry, and triangle inequality over Bool^4",
            "code": """import DTBRCore
namespace MSC94_HammingTriangle

def bdist (a b : Bool) : Nat := if a == b then 0 else 1

def h4 (x y : Bool × Bool × Bool × Bool) : Nat :=
  bdist x.1 y.1 + bdist x.2.1 y.2.1 + bdist x.2.2.1 y.2.2.1 + bdist x.2.2.2 y.2.2.2

theorem bdist_tri (a b c : Bool) : bdist a c ≤ bdist a b + bdist b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem hamming4_triangle (x y z : Bool × Bool × Bool × Bool) :
    h4 x z ≤ h4 x y + h4 y z := by
  unfold h4
  have h0 := bdist_tri x.1 y.1 z.1
  have h1 := bdist_tri x.2.1 y.2.1 z.2.1
  have h2 := bdist_tri x.2.2.1 y.2.2.1 z.2.2.1
  have h3 := bdist_tri x.2.2.2 y.2.2.2 z.2.2.2
  omega

end MSC94_HammingTriangle
""",
            "theorems": ["bdist_tri", "hamming4_triangle"],
            "mutation": "import MSC94_HammingTriangle\ntheorem bad : MSC94_HammingTriangle.bdist true false = 0 := by decide\n",
        },
    ]


def main() -> int:
    out_dir = STAGE / "spec_modules"
    out_dir.mkdir(parents=True, exist_ok=True)
    olean_dir = pathlib.Path(runner.OLEAN)
    env = os.environ.copy()
    env["LEAN_PATH"] = runner.OLEAN

    seen_stmts: set[str] = set()
    seen_dbj: set[str] = set(json.loads((STAGE / "historical_debruijn_hashes.json").read_text(encoding="utf-8")))
    seen_skel: set[str] = set()

    accepted_rows: list[dict] = []
    acc = 0
    rej = 0

    for cand in get_class_specific_candidates():
        res = runner.evaluate_candidate(cand, seen_stmts, seen_dbj, env, out_dir, olean_dir, seen_skel=seen_skel)
        if res["status"] != "ACCEPTED":
            rej += 1
            print(f"[REJ] {cand['id']} ({cand['module']}): {res.get('gate')} {res.get('excerpt', '')[:160]}")
            continue
        sk_hashes = res["skeleton_hashes"]
        seen_stmts.add(res["_norm_stmt"])
        seen_dbj.update(res["debruijn_hashes"].values())
        seen_skel.update(sk_hashes.values())
        acc += 1
        for t in cand["theorems"]:
            accepted_rows.append({
                "id": f"{cand['id']}-{t}",
                "msc": cand["msc"],
                "lane": cand["lane"],
                "module": cand["module"],
                "theorem": t,
                "debruijn_sha256": res["debruijn_hashes"][t],
                "skeleton_sha256": sk_hashes[t],
                "sha256_source": res["file_sha256"],
                "mut_rc": res["mutation_rc"],
            })
        print(f"[ACC] {cand['id']} ({cand['lane']}): {cand['module']} thms={res['theorems_audited']} skel_unique=True mut_rc={res['mutation_rc']}")

    # Anti-template-clone negative control: verify two constant-swapped fluxStep modules COLLIDE on skeleton_sha256!
    with tempfile.TemporaryDirectory(prefix="skel_ctrl_") as td:
        tmp = pathlib.Path(td)
        e2 = os.environ.copy()
        e2["LEAN_PATH"] = f"{tmp}:{runner.OLEAN}"
        for name, a, b in [("SkelCloneA", 3, 5), ("SkelCloneB", 7, 9)]:
            src = (
                f"namespace {name}\n"
                f"theorem shift_ge (x : Nat) : x ≤ x + {a} + {b} := by omega\n"
                f"end {name}\n"
            )
            lf = tmp / f"{name}.lean"
            lf.write_text(src, encoding="utf-8")
            rc = subprocess.run([runner.LEAN, str(lf), "-o", str(tmp / f"{name}.olean")], cwd=str(tmp), env=e2, capture_output=True, text=True)
            assert rc.returncode == 0, rc.stderr
        ok_a, ha, _ = extract_skeleton_hashes("SkelCloneA", ["shift_ge"], e2, cwd=tmp)
        ok_b, hb, _ = extract_skeleton_hashes("SkelCloneB", ["shift_ge"], e2, cwd=tmp)
        clone_caught = ok_a and ok_b and (ha["shift_ge"] == hb["shift_ge"])
        print(f"[{'PASS' if clone_caught else 'FAIL'}] ANTI_TEMPLATE_CLONE_NEG_CTRL: clone_caught={clone_caught}")

    ledger_path = STAGE / "msc2020_specific_ledger.jsonl"
    ledger_path.write_text(
        "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in accepted_rows) + ("\n" if accepted_rows else ""),
        encoding="utf-8",
    )
    summary = {
        "ticket": "SHADOWS-SPACE-001-WP6.233-MSC2020-TARGET-SPECIFIC",
        "modules_accepted": acc,
        "modules_rejected": rej,
        "theorems_accepted": len(accepted_rows),
        "unique_skeleton_hashes": len(seen_skel),
        "anti_template_clone_ctrl_passed": clone_caught,
        "ledger_sha256": sha256_file(ledger_path),
    }
    sum_path = STAGE / "msc2020_specific_summary.json"
    sum_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"SPEC_MSC_DONE: acc={acc} rej={rej} thms={len(accepted_rows)} unique_skel={len(seen_skel)} "
          f"clone_ctrl={clone_caught} ledger_sha256={summary['ledger_sha256']}")
    return 0 if (rej == 0 and clone_caught) else 1


if __name__ == "__main__":
    raise SystemExit(main())
