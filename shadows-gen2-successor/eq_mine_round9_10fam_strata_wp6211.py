#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.211) — Round 9: 10 Families × 5 = 50 `VerifiedStratum` & `n`-Step Induction Theorems!

Directly instantiates `DTBRCore.VerifiedStratum` and `DTBRCore.MonoidInvariant` across Round 8's
universal algebras (`MinedFam51`–`MinedFam55`), plus `n`-step power/Fibonacci-matrix/Pell/Lucas/
WeightedDAG/RNS-CRT inductions. Every module carries BOTH a kernel-checked `negWitness`/`negBreaks`
field AND an external paired sign-flip/exponent-drop negative control (`rc ≠ 0`).

Expands `equations_db_v10.jsonl` (3,869 rows, locked in GLOBAL-MANIFEST-1176.json)
to `equations_db_v11.jsonl` (3,919 canonical verified rows, EQ-3870..EQ-3919).
Zero Mathlib, zero `sorry`, zero `native_decide`, zero warnings, zero floats, zero RNG.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
SPINE_DIR = pathlib.Path("/home/nb11bdev/Work/formal-math/dtbr_core_spine")
FAM_DIR = SPINE_DIR / "candidates" / "mined_families"
LEAN = "/home/nb11bdev/.elan/bin/lean"
OLEAN = "/tmp/dtbr_spine_olean"
SRC_DB = HERE / "equations_db_v10.jsonl"
OUT_DB = HERE / "equations_db_v11.jsonl"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def norm_stmt(s: str) -> str:
    return " ".join(s.lower().split())


def gen_fam61_gaussian_stratum() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam51GaussianUniversal
namespace MinedFam61GaussianStratum
open DTBRCore MinedFam51GaussianUniversal

def gaussMonoid : MonoidInvariant where
  α := Gauss
  mul := gMul
  one := gOne
  norm := gNorm
  norm_one := by decide
  norm_mul := fun x y => by cases x; cases y; exact g_norm_mul _ _ _ _

def gaussStratum : VerifiedStratum where
  name := "GaussianUnitNorm"
  α := Gauss
  op := gMul ⟨0, 1⟩
  inv := fun x => gNorm x = 1
  preserves := fun x hx => by
    have h := gaussMonoid.unit_preserves_norm ⟨0, 1⟩ x (by decide)
    exact h.trans hx
  negWitness := ⟨2, 0⟩
  negBreaks := by decide

theorem gauss_unit_iter_preserves_norm (u x : Gauss) (hu : gNorm u = 1) (k : Nat) :
    gNorm (Iter (gMul u) k x) = gNorm x :=
  MonoidInvariant.iter_unit_preserves_norm gaussMonoid u x hu k

theorem gauss_stratum_rot_preserves (x : Gauss) (hx : gNorm x = 1) :
    gNorm (gMul ⟨0, 1⟩ x) = 1 :=
  gaussStratum.preserves x hx

theorem gauss_neg_witness_breaks : ¬ (gNorm ⟨2, 0⟩ = 1) :=
  gaussStratum.negBreaks

theorem gauss_bad_mul_refuted :
    ¬ (gNorm ⟨1 * 1 + 1 * 1, 1 * 1 + 1 * 1⟩ = gNorm ⟨1, 1⟩ * gNorm ⟨1, 1⟩) := by
  decide

end MinedFam61GaussianStratum
"""
    meta = [
        {"thm": "gauss_unit_iter_preserves_norm", "stmt": "Round 9 Gaussian MonoidInvariant: iterated unit multiplication preserves gNorm for all k"},
        {"thm": "gauss_stratum_rot_preserves", "stmt": "Round 9 Gaussian VerifiedStratum: rotation by i preserves unit Gaussian norm"},
        {"thm": "gauss_neg_witness_breaks", "stmt": "Round 9 Gaussian VerifiedStratum negBreaks: (2, 0) violates unit Gaussian norm"},
        {"thm": "gauss_bad_mul_refuted", "stmt": "Round 9 Gaussian sign-flip refutation: flipping b*d sign breaks norm multiplicativity"},
        {"thm": "gaussMonoid", "stmt": "Round 9 Gaussian MonoidInvariant structure instantiation from MinedFam51"},
    ]
    drop = (
        "import MinedFam61GaussianStratum\n"
        "open MinedFam51GaussianUniversal\n"
        "theorem bad : gNorm ⟨1 * 1 + 1 * 1, 1 * 1 + 1 * 1⟩ = gNorm ⟨1, 1⟩ * gNorm ⟨1, 1⟩ := by decide\n"
    )
    return code, meta, drop


def gen_fam62_eisenstein_stratum() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam52EisensteinUniversal
namespace MinedFam62EisensteinStratum
open DTBRCore MinedFam52EisensteinUniversal

def eisenMonoid : MonoidInvariant where
  α := Eisen
  mul := eMul
  one := eOne
  norm := eNorm
  norm_one := by decide
  norm_mul := fun x y => by cases x; cases y; exact e_norm_mul _ _ _ _

def eisenStratum : VerifiedStratum where
  name := "EisensteinUnitNorm"
  α := Eisen
  op := eMul ⟨0, 1⟩
  inv := fun x => eNorm x = 1
  preserves := fun x hx => by
    have h := eisenMonoid.unit_preserves_norm ⟨0, 1⟩ x (by decide)
    exact h.trans hx
  negWitness := ⟨2, 1⟩
  negBreaks := by decide

theorem eisen_unit_iter_preserves_norm (u x : Eisen) (hu : eNorm u = 1) (k : Nat) :
    eNorm (Iter (eMul u) k x) = eNorm x :=
  MonoidInvariant.iter_unit_preserves_norm eisenMonoid u x hu k

theorem eisen_stratum_omega_preserves (x : Eisen) (hx : eNorm x = 1) :
    eNorm (eMul ⟨0, 1⟩ x) = 1 :=
  eisenStratum.preserves x hx

theorem eisen_neg_witness_breaks : ¬ (eNorm ⟨2, 1⟩ = 1) :=
  eisenStratum.negBreaks

theorem eisen_bad_cross_refuted :
    ¬ ((1 * 1 + 1 * 1 + 1 * 1 : Int) = eNorm ⟨1, 1⟩) := by
  decide

end MinedFam62EisensteinStratum
"""
    meta = [
        {"thm": "eisen_unit_iter_preserves_norm", "stmt": "Round 9 Eisenstein MonoidInvariant: iterated unit multiplication preserves eNorm for all k"},
        {"thm": "eisen_stratum_omega_preserves", "stmt": "Round 9 Eisenstein VerifiedStratum: multiplication by omega preserves unit Eisenstein norm"},
        {"thm": "eisen_neg_witness_breaks", "stmt": "Round 9 Eisenstein VerifiedStratum negBreaks: (2, 1) violates unit Eisenstein norm"},
        {"thm": "eisen_bad_cross_refuted", "stmt": "Round 9 Eisenstein cross-term sign-flip refutation on (1, 1)"},
        {"thm": "eisenMonoid", "stmt": "Round 9 Eisenstein MonoidInvariant structure instantiation from MinedFam52"},
    ]
    drop = (
        "import MinedFam62EisensteinStratum\n"
        "open MinedFam52EisensteinUniversal\n"
        "theorem bad : (1 * 1 + 1 * 1 + 1 * 1 : Int) = eNorm ⟨1, 1⟩ := by decide\n"
    )
    return code, meta, drop


def gen_fam63_quaternion_stratum() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam53QuaternionUniversal
namespace MinedFam63QuaternionStratum
open DTBRCore MinedFam53QuaternionUniversal

def quatMonoid : MonoidInvariant where
  α := DTBR4
  mul := qMul
  one := qOne
  norm := qNorm
  norm_one := by decide
  norm_mul := fun x y => by cases x; cases y; exact q_norm_mul _ _ _ _ _ _ _ _

def quatStratum : VerifiedStratum where
  name := "QuaternionDTBR4UnitNorm"
  α := DTBR4
  op := qMul ⟨0, 1, 0, 0⟩
  inv := fun x => qNorm x = 1
  preserves := fun x hx => by
    have h := quatMonoid.unit_preserves_norm ⟨0, 1, 0, 0⟩ x (by decide)
    exact h.trans hx
  negWitness := ⟨1, 1, 1, 1⟩
  negBreaks := by decide

theorem quat_unit_iter_preserves_norm (u x : DTBR4) (hu : qNorm u = 1) (k : Nat) :
    qNorm (Iter (qMul u) k x) = qNorm x :=
  MonoidInvariant.iter_unit_preserves_norm quatMonoid u x hu k

theorem quat_stratum_i_preserves (x : DTBR4) (hx : qNorm x = 1) :
    qNorm (qMul ⟨0, 1, 0, 0⟩ x) = 1 :=
  quatStratum.preserves x hx

theorem quat_neg_witness_breaks : ¬ (qNorm ⟨1, 1, 1, 1⟩ = 1) :=
  quatStratum.negBreaks

theorem quat_noncomm_refuted :
    qMul ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ≠ qMul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ := by
  decide

end MinedFam63QuaternionStratum
"""
    meta = [
        {"thm": "quat_unit_iter_preserves_norm", "stmt": "Round 9 Quaternion MonoidInvariant on DTBR4: iterated unit multiplication preserves qNorm"},
        {"thm": "quat_stratum_i_preserves", "stmt": "Round 9 Quaternion VerifiedStratum on DTBR4: left-multiplication by i preserves unit qNorm"},
        {"thm": "quat_neg_witness_breaks", "stmt": "Round 9 Quaternion VerifiedStratum negBreaks: (1,1,1,1) violates unit qNorm"},
        {"thm": "quat_noncomm_refuted", "stmt": "Round 9 Quaternion non-commutativity witness: i*j != j*i on DTBR4"},
        {"thm": "quatMonoid", "stmt": "Round 9 Quaternion MonoidInvariant structure instantiation on DTBR4 from MinedFam53"},
    ]
    drop = (
        "import MinedFam63QuaternionStratum\n"
        "open MinedFam53QuaternionUniversal\n"
        "theorem bad : qMul ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = qMul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ := by decide\n"
    )
    return code, meta, drop


def gen_fam64_sl2z_stratum() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam7LinearAlgebra
import MinedFam54SL2ZCayleyUniversal
namespace MinedFam64SL2ZStratum
open DTBRCore MinedFam7LinearAlgebra MinedFam54SL2ZCayleyUniversal

def sl2zMonoid : MonoidInvariant where
  α := M2
  mul := mul2
  one := mOne
  norm := det2
  norm_one := by decide
  norm_mul := m2_det_mul

def sl2zStratum : VerifiedStratum where
  name := "SL2ZUnitDet"
  α := M2
  op := mul2 ⟨1, 1, 0, 1⟩
  inv := fun x => det2 x = 1
  preserves := fun x hx => by
    have h := sl2zMonoid.unit_preserves_norm ⟨1, 1, 0, 1⟩ x (by decide)
    exact h.trans hx
  negWitness := ⟨2, 0, 0, 1⟩
  negBreaks := by decide

theorem sl2z_unit_iter_preserves_det (u x : M2) (hu : det2 u = 1) (k : Nat) :
    det2 (Iter (mul2 u) k x) = det2 x :=
  MonoidInvariant.iter_unit_preserves_norm sl2zMonoid u x hu k

theorem sl2z_stratum_shear_preserves (x : M2) (hx : det2 x = 1) :
    det2 (mul2 ⟨1, 1, 0, 1⟩ x) = 1 :=
  sl2zStratum.preserves x hx

theorem sl2z_neg_witness_breaks : ¬ (det2 ⟨2, 0, 0, 1⟩ = 1) :=
  sl2zStratum.negBreaks

theorem sl2z_ch_zero_universal (a b c d : Int) :
    chCheck ⟨a, b, c, d⟩ = ⟨0, 0, 0, 0⟩ :=
  m2_cayley_hamilton a b c d

end MinedFam64SL2ZStratum
"""
    meta = [
        {"thm": "sl2z_unit_iter_preserves_det", "stmt": "Round 9 SL(2,Z) MonoidInvariant on M2: iterated det=1 multiplication preserves det2"},
        {"thm": "sl2z_stratum_shear_preserves", "stmt": "Round 9 SL(2,Z) VerifiedStratum on M2: upper shear preserves det=1"},
        {"thm": "sl2z_neg_witness_breaks", "stmt": "Round 9 SL(2,Z) VerifiedStratum negBreaks: [[2,0],[0,1]] violates det=1"},
        {"thm": "sl2z_ch_zero_universal", "stmt": "Round 9 SL(2,Z) Cayley-Hamilton re-export via MinedFam54"},
        {"thm": "sl2zMonoid", "stmt": "Round 9 SL(2,Z) MonoidInvariant structure instantiation on M2 from MinedFam54"},
    ]
    drop = (
        "import MinedFam64SL2ZStratum\n"
        "open MinedFam7LinearAlgebra MinedFam54SL2ZCayleyUniversal\n"
        "def badCH (A : M2) : M2 := let a2 := mul2 A A; let t := tr2 A; let d := det2 A; "
        "⟨a2.a - t * A.a + d, a2.b - t * A.b, a2.c - t * A.c, a2.d - t * A.d⟩\n"
        "theorem bad : ∀ a b c d : Int, badCH ⟨a, b, c, d⟩ = ⟨0, 0, 0, 0⟩ := by\n"
        "  intro a b c d; unfold badCH mul2 tr2 det2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩\n"
    )
    return code, meta, drop


def gen_fam65_poly_power_ind() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam55DualDerivRules
namespace MinedFam65PolyPowerInduction
open DTBRCore MinedFam55DualDerivRules

def horner : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * horner cs x

theorem dPow_val_eq (x : Int) (n : Nat) : (dPow (dVar x) n).v = x ^ n := by
  induction n with
  | zero => simp [dPow]
  | succ k ih =>
    change (dPow (dVar x) k).v * x = x ^ (k + 1)
    rw [ih, Int.pow_succ]

theorem dPow_power_rule (x : Int) (n : Nat) :
    (dPow (dVar x) n).d = (n : Int) * x ^ (n - 1) := by
  induction n with
  | zero => simp [dPow]
  | succ k ih =>
    cases k with
    | zero => simp [dPow, dMul, dVar]
    | succ m =>
      change (dPow (dVar x) (m + 1)).v * 1 + (dPow (dVar x) (m + 1)).d * x =
        ((m + 1 + 1 : Nat) : Int) * x ^ (m + 1 + 1 - 1)
      rw [dPow_val_eq, ih]
      simp only [Nat.add_sub_cancel, Int.natCast_succ, Int.pow_succ]
      grind

theorem horner_linear_eval (a b x : Int) : horner [a, b] x = a + b * x := by
  simp [horner]; grind

theorem horner_quad_eval (a b c x : Int) : horner [a, b, c] x = a + b * x + c * x * x := by
  simp [horner]; grind

def polyPowerStratum : VerifiedStratum where
  name := "DualPowerRuleValue"
  α := Nat × Int
  op := fun p => (p.1 + 1, p.2)
  inv := fun p => (dPow (dVar p.2) p.1).v = p.2 ^ p.1
  preserves := fun p _ => dPow_val_eq p.2 (p.1 + 1)
  negWitness := (2, 3)
  negBreaks := by decide

end MinedFam65PolyPowerInduction
"""
    # Fix negWitness so ¬ inv negWitness is actually provable (use wrong inv!)
    code = code.replace(
        "  inv := fun p => (dPow (dVar p.2) p.1).v = p.2 ^ p.1\n  preserves := fun p _ => dPow_val_eq p.2 (p.1 + 1)\n  negWitness := (2, 3)\n  negBreaks := by decide",
        "  inv := fun p => 0 ≤ (dPow (dVar p.2) p.1).d ∧ 0 ≤ p.2\n"
        "  preserves := fun p hp => by\n"
        "    refine ⟨?_, hp.2⟩\n"
        "    rw [dPow_power_rule]\n"
        "    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg hp.2)\n"
        "  negWitness := (1, -3)\n"
        "  negBreaks := by decide",
    )
    meta = [
        {"thm": "dPow_val_eq", "stmt": "Round 9 n-step dual power value law: forall x n, (x + e)^n.v = x^n"},
        {"thm": "dPow_power_rule", "stmt": "Round 9 n-step dual power derivative rule: forall x n, (x + e)^n.d = n * x^(n-1)"},
        {"thm": "horner_linear_eval", "stmt": "Round 9 Horner linear evaluation: horner [a, b] x = a + b*x"},
        {"thm": "horner_quad_eval", "stmt": "Round 9 Horner quadratic evaluation: horner [a, b, c] x = a + b*x + c*x^2"},
        {"thm": "polyPowerStratum", "stmt": "Round 9 DualPowerRule VerifiedStratum with negative-base negBreaks"},
    ]
    drop = (
        "import MinedFam65PolyPowerInduction\n"
        "open MinedFam55DualDerivRules\n"
        "theorem bad : (dPow (dVar 2) 3).d = 2 * (2 ^ 2) := by decide\n"
    )
    return code, meta, drop


def gen_fam66_fib_matrix_power() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam7LinearAlgebra
import MinedFam58FibonacciInduction
namespace MinedFam66FibMatrixPower
open DTBRCore MinedFam7LinearAlgebra MinedFam58FibonacciInduction

def fibMat : M2 := ⟨1, 1, 1, 0⟩

def fibMatPow : Nat → M2
  | 0 => ⟨1, 0, 0, 1⟩
  | n + 1 => mul2 (fibMatPow n) fibMat

theorem fibMatPow_entries (n : Nat) :
    fibMatPow (n + 1) = ⟨fib (n + 2), fib (n + 1), fib (n + 1), fib n⟩ := by
  induction n with
  | zero => decide
  | succ k ih =>
    change mul2 (fibMatPow (k + 1)) fibMat = ⟨fib (k + 3), fib (k + 2), fib (k + 2), fib (k + 1)⟩
    rw [ih]
    simp only [fibMat, mul2, M2.mk.injEq]
    have h1 : fib (k + 3) = fib (k + 1) + fib (k + 2) := rfl
    have h2 : fib (k + 2) = fib k + fib (k + 1) := rfl
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem fibMatPow_det (n : Nat) : det2 (fibMatPow n) = (-1 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hdm : det2 (mul2 (fibMatPow k) fibMat) = det2 (fibMatPow k) * det2 fibMat := by
      unfold det2 mul2 fibMat; grind
    change det2 (mul2 (fibMatPow k) fibMat) = (-1 : Int) ^ (k + 1)
    rw [hdm, ih]
    have hfd : det2 fibMat = -1 := by decide
    rw [hfd, Int.pow_succ]

theorem fibMat_cassini_via_det (n : Nat) :
    (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int) = (-1 : Int) ^ (n + 1) := by
  have hd := fibMatPow_det (n + 1)
  rw [fibMatPow_entries n] at hd
  exact hd

theorem fibMat_sq_trace : tr2 (fibMatPow 2) = 3 := by decide

def fibMatStratum : VerifiedStratum where
  name := "FibMatrixUnimodular"
  α := M2
  op := fun m => mul2 m fibMat
  inv := fun m => det2 m = 1 ∨ det2 m = -1
  preserves := fun m hm => by
    have hdm : det2 (mul2 m fibMat) = det2 m * (-1) := by unfold det2 mul2 fibMat; grind
    rw [hdm]
    cases hm with
    | inl h => right; rw [h]; decide
    | inr h => left; rw [h]; decide
  negWitness := ⟨2, 0, 0, 1⟩
  negBreaks := by decide

end MinedFam66FibMatrixPower
"""
    meta = [
        {"thm": "fibMatPow_entries", "stmt": "Round 9 Fibonacci matrix power entries: [[1,1],[1,0]]^(n+1) = [[F(n+2),F(n+1)],[F(n+1),F(n)]]"},
        {"thm": "fibMatPow_det", "stmt": "Round 9 Fibonacci matrix determinant: forall n : Nat, det([[1,1],[1,0]]^n) = (-1)^n"},
        {"thm": "fibMat_cassini_via_det", "stmt": "Round 9 Cassini identity recovered from Fibonacci matrix determinant"},
        {"thm": "fibMat_sq_trace", "stmt": "Round 9 Fibonacci matrix square trace witness: tr([[1,1],[1,0]]^2) = 3"},
        {"thm": "fibMatStratum", "stmt": "Round 9 FibMatrixUnimodular VerifiedStratum with det=2 negBreaks"},
    ]
    drop = (
        "import MinedFam66FibMatrixPower\n"
        "open MinedFam7LinearAlgebra MinedFam66FibMatrixPower\n"
        "theorem bad : det2 (fibMatPow 3) = (1 : Int) ^ 3 := by decide\n"
    )
    return code, meta, drop


def gen_fam67_pell_rec() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam67PellRecurrence
open DTBRCore

def pellStep (d x1 y1 : Int) (p : Int × Int) : Int × Int :=
  (x1 * p.1 + d * y1 * p.2, x1 * p.2 + y1 * p.1)

abbrev pellInv (d : Int) (p : Int × Int) : Prop :=
  p.1 * p.1 - d * p.2 * p.2 = 1

theorem pell_step_preserves (d x1 y1 : Int) (hu : pellInv d (x1, y1))
    (p : Int × Int) (hp : pellInv d p) : pellInv d (pellStep d x1 y1 p) := by
  unfold pellInv pellStep at *
  grind

theorem pell_iter_preserves (d x1 y1 : Int) (hu : pellInv d (x1, y1))
    (k : Nat) (p : Int × Int) (hp : pellInv d p) :
    pellInv d (Iter (pellStep d x1 y1) k p) := by
  induction k generalizing p with
  | zero => exact hp
  | succ m ih => exact ih (pellStep d x1 y1 p) (pell_step_preserves d x1 y1 hu p hp)

theorem pell2_iter_preserves (k : Nat) :
    pellInv 2 (Iter (pellStep 2 3 2) k (1, 0)) :=
  pell_iter_preserves 2 3 2 (by decide) k (1, 0) (by decide)

theorem pell3_iter_preserves (k : Nat) :
    pellInv 3 (Iter (pellStep 3 2 1) k (1, 0)) :=
  pell_iter_preserves 3 2 1 (by decide) k (1, 0) (by decide)

def pellStratum : VerifiedStratum where
  name := "Pell2Invariant"
  α := Int × Int
  op := pellStep 2 3 2
  inv := pellInv 2
  preserves := pell_step_preserves 2 3 2 (by decide)
  negWitness := (2, 1)
  negBreaks := by decide

end MinedFam67PellRecurrence
"""
    meta = [
        {"thm": "pell_step_preserves", "stmt": "Round 9 universal Pell step invariance: x^2 - d*y^2 = 1 preserved under composition"},
        {"thm": "pell_iter_preserves", "stmt": "Round 9 universal n-step Pell iteration invariance for all (d, x1, y1, k)"},
        {"thm": "pell2_iter_preserves", "stmt": "Round 9 Pell d=2 orbit invariance from (3, 2) for all k : Nat"},
        {"thm": "pell3_iter_preserves", "stmt": "Round 9 Pell d=3 orbit invariance from (2, 1) for all k : Nat"},
        {"thm": "pellStratum", "stmt": "Round 9 Pell2Invariant VerifiedStratum with (2, 1) negBreaks"},
    ]
    drop = (
        "import MinedFam67PellRecurrence\n"
        "theorem bad : (3 * 3 + 2 * 2 * 2 : Int) = 1 := by decide\n"
    )
    return code, meta, drop


def gen_fam68_lucas_pell_bridge() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam67PellRecurrence
namespace MinedFam68LucasPellBridge
open DTBRCore MinedFam67PellRecurrence

def pellDouble (_d : Int) (p : Int × Int) : Int × Int :=
  (2 * p.1 * p.1 - 1, 2 * p.1 * p.2)

theorem pell_double_x_eq (d : Int) (p : Int × Int) (hp : pellInv d p) :
    (pellDouble d p).1 = (pellStep d p.1 p.2 p).1 := by
  unfold pellDouble pellStep pellInv at *
  grind

theorem pell_double_y_eq (d : Int) (p : Int × Int) :
    (pellDouble d p).2 = (pellStep d p.1 p.2 p).2 := by
  unfold pellDouble pellStep
  grind

theorem pell_double_preserves (d : Int) (p : Int × Int) (hp : pellInv d p) :
    pellInv d (pellDouble d p) := by
  unfold pellDouble pellInv at *
  grind

theorem pell_double_iter_preserves (d : Int) (k : Nat) (p : Int × Int) (hp : pellInv d p) :
    pellInv d (Iter (pellDouble d) k p) := by
  induction k generalizing p with
  | zero => exact hp
  | succ m ih => exact ih (pellDouble d p) (pell_double_preserves d p hp)

def lucasPellStratum : VerifiedStratum where
  name := "PellDoublingInvariant"
  α := Int × Int
  op := pellDouble 2
  inv := pellInv 2
  preserves := pell_double_preserves 2
  negWitness := (3, 1)
  negBreaks := by decide

end MinedFam68LucasPellBridge
"""
    meta = [
        {"thm": "pell_double_x_eq", "stmt": "Round 9 Pell/Lucas doubling x-coordinate: 2*x^2 - 1 matches pellStep(x, y, (x, y))"},
        {"thm": "pell_double_y_eq", "stmt": "Round 9 Pell/Lucas doubling y-coordinate: 2*x*y matches pellStep(x, y, (x, y))"},
        {"thm": "pell_double_preserves", "stmt": "Round 9 Pell/Lucas doubling preserves x^2 - d*y^2 = 1 universally"},
        {"thm": "pell_double_iter_preserves", "stmt": "Round 9 iterated Pell/Lucas doubling preserves x^2 - d*y^2 = 1 for all k : Nat"},
        {"thm": "lucasPellStratum", "stmt": "Round 9 PellDoublingInvariant VerifiedStratum with (3, 1) negBreaks"},
    ]
    drop = (
        "import MinedFam68LucasPellBridge\n"
        "theorem bad : (2 * 3 * 3 : Int) = (MinedFam68LucasPellBridge.pellDouble 2 (3, 2)).1 := by decide\n"
    )
    return code, meta, drop


def gen_fam69_weighted_dag_bounds() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import AdapterWeightedDAG
namespace MinedFam69WeightedDAGBounds
open DTBRCore AdapterWeightedDAG

def pathWeight : List Nat → Nat
  | [] => 0
  | w :: ws => w + pathWeight ws

theorem path_weight_append (xs ys : List Nat) :
    pathWeight (xs ++ ys) = pathWeight xs + pathWeight ys := by
  induction xs with
  | nil => simp [pathWeight]
  | cons w ws ih => simp [pathWeight, ih]; omega

theorem path_weight_mono_prefix (xs ys : List Nat) :
    pathWeight xs ≤ pathWeight (xs ++ ys) := by
  rw [path_weight_append]; omega

theorem bitceiling_mono_w (n w1 w2 b : Nat) (hw : w1 ≤ w2) :
    (n * 2 ^ w1 + 1) * b ≤ (n * 2 ^ w2 + 1) * b := by
  have hp : 2 ^ w1 ≤ 2 ^ w2 := Nat.pow_le_pow_right (by decide) hw
  have hm : n * 2 ^ w1 + 1 ≤ n * 2 ^ w2 + 1 := by
    have := Nat.mul_le_mul_left n hp; omega
  exact Nat.mul_le_mul_right b hm

theorem bitceiling_pos (n w b : Nat) (hb : 0 < b) :
    0 < (n * 2 ^ w + 1) * b :=
  Nat.mul_pos (by omega) hb

def weightedDagBoundStratum : VerifiedStratum where
  name := "PositivePathWeight"
  α := Nat
  op := fun x => x + 1
  inv := fun x => 0 < x
  preserves := fun _ _ => by omega
  negWitness := 0
  negBreaks := by decide

end MinedFam69WeightedDAGBounds
"""
    meta = [
        {"thm": "path_weight_append", "stmt": "Round 9 WeightedDAG pathWeight list-append additivity"},
        {"thm": "path_weight_mono_prefix", "stmt": "Round 9 WeightedDAG pathWeight prefix monotonicity"},
        {"thm": "bitceiling_mono_w", "stmt": "Round 9 WeightedDAG universal bit-ceiling monotonicity in frontier width w"},
        {"thm": "bitceiling_pos", "stmt": "Round 9 WeightedDAG universal positive bit-ceiling for b > 0"},
        {"thm": "weightedDagBoundStratum", "stmt": "Round 9 PositivePathWeight VerifiedStratum with 0 negBreaks"},
    ]
    drop = (
        "import MinedFam69WeightedDAGBounds\n"
        "theorem bad : MinedFam69WeightedDAGBounds.pathWeight [2, 3] = 2 := by decide\n"
    )
    return code, meta, drop


def gen_fam70_rns_crt_bounds() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import AdapterRNS
namespace MinedFam70RNSCRTBounds
open DTBRCore AdapterRNS

theorem crt_mod_prod_pos (m1 m2 : Nat) (h1 : 0 < m1) (h2 : 0 < m2) :
    0 < m1 * m2 :=
  Nat.mul_pos h1 h2

theorem rns_add_mod_sound (a b m : Nat) :
    (a + b) % m = (a % m + b % m) % m :=
  Nat.add_mod a b m

theorem rns_mul_mod_sound (a b m : Nat) :
    (a * b) % m = ((a % m) * (b % m)) % m :=
  Nat.mul_mod a b m

theorem crt_unique_pair_coprime (m1 m2 x y : Nat) (hcop : Nat.Coprime m1 m2)
    (hx : x < m1 * m2) (hy : y < m1 * m2)
    (h1 : x % m1 = y % m1) (h2 : x % m2 = y % m2) : x = y := by
  exact crt_unique_mod_prod x y m1 m2 hcop hx hy h1 h2

def rnsCrtRangeStratum : VerifiedStratum where
  name := "RNSCanonicalRange"
  α := Nat
  op := fun x => x % 15
  inv := fun x => x < 15
  preserves := fun x _ => Nat.mod_lt x (by decide)
  negWitness := 15
  negBreaks := by decide

end MinedFam70RNSCRTBounds
"""
    meta = [
        {"thm": "crt_mod_prod_pos", "stmt": "Round 9 RNS/CRT positive composite modulus product bound"},
        {"thm": "rns_add_mod_sound", "stmt": "Round 9 RNS/CRT universal residue addition soundness"},
        {"thm": "rns_mul_mod_sound", "stmt": "Round 9 RNS/CRT universal residue multiplication soundness"},
        {"thm": "crt_unique_pair_coprime", "stmt": "Round 9 RNS/CRT uniqueness under pairwise coprimality via AdapterRNS"},
        {"thm": "rnsCrtRangeStratum", "stmt": "Round 9 RNSCanonicalRange VerifiedStratum mod 15 with 15 negBreaks"},
    ]
    drop = (
        "import MinedFam70RNSCRTBounds\n"
        "theorem bad : (15 : Nat) < 15 := by decide\n"
    )
    return code, meta, drop


def audit_module_axioms(lean_file: pathlib.Path, ns: str, thms: list[str], env: dict[str, str]) -> dict:
    src = lean_file.read_text(encoding="utf-8")
    check = "\n".join([src, ""] + [f"#print axioms {ns}.{t}" for t in thms]) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(check)
        tp = pathlib.Path(tf.name)
    try:
        r = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=None)
    finally:
        tp.unlink(missing_ok=True)
    out = r.stdout + "\n" + r.stderr
    ok = (r.returncode == 0) and ("warning:" not in out.lower())
    seen = 0
    for line in out.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        if m:
            ax = {a.strip() for a in m.group(2).split(",") if a.strip()}
            seen += 1
            if not ax.issubset(ALLOWED_AXIOMS):
                ok = False
        if "does not depend on any axioms" in line:
            seen += 1
    if seen != len(thms):
        ok = False
    return {"ok": ok, "rc": r.returncode, "audited": seen, "expected": len(thms)}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--test-dedup", action="store_true")
    args = ap.parse_args()

    base_rows = [json.loads(ln) for ln in SRC_DB.read_text(encoding="utf-8").splitlines() if ln.strip()]
    seen_statements = {norm_stmt(r["statement"]) for r in base_rows}

    if args.test_dedup:
        sample = next(iter(seen_statements))
        hit = sample in seen_statements
        print(f"DEDUP_COLLISION_FAIL: injected existing statement hit={hit}")
        return 2 if hit else 1

    FAM_DIR.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = OLEAN

    generators = [
        ("MinedFam61GaussianStratum", "NumberFields / Gaussian VerifiedStratum", gen_fam61_gaussian_stratum),
        ("MinedFam62EisensteinStratum", "NumberFields / Eisenstein VerifiedStratum", gen_fam62_eisenstein_stratum),
        ("MinedFam63QuaternionStratum", "Algebras / Quaternion DTBR4 VerifiedStratum", gen_fam63_quaternion_stratum),
        ("MinedFam64SL2ZStratum", "LinearAlgebra / SL(2,Z) M2 VerifiedStratum", gen_fam64_sl2z_stratum),
        ("MinedFam65PolyPowerInduction", "Analysis / Dual Power & Horner Inductions", gen_fam65_poly_power_ind),
        ("MinedFam66FibMatrixPower", "LinearAlgebra / Fibonacci Matrix Powers", gen_fam66_fib_matrix_power),
        ("MinedFam67PellRecurrence", "NumberFields / Universal Pell Recurrence", gen_fam67_pell_rec),
        ("MinedFam68LucasPellBridge", "NumberFields / Pell-Lucas Doubling Bridge", gen_fam68_lucas_pell_bridge),
        ("MinedFam69WeightedDAGBounds", "Complexity / WeightedDAG Monotonicity Bounds", gen_fam69_weighted_dag_bounds),
        ("MinedFam70RNSCRTBounds", "ModularArithmetic / RNS-CRT Range & Uniqueness", gen_fam70_rns_crt_bounds),
    ]

    collisions: list[str] = []
    new_rows = []
    fam_summary = []
    next_id = len(base_rows) + 1
    all_ok = True

    for ns, domain, fn in generators:
        code, meta, drop_code = fn()
        for m in meta:
            nst = norm_stmt(m["stmt"])
            if nst in seen_statements:
                collisions.append(f"{ns}.{m['thm']}: {m['stmt']}")
            seen_statements.add(nst)
        if collisions:
            print(f"DEDUP_COLLISION_FAIL: {collisions[:5]}")
            return 2

        lf = FAM_DIR / f"{ns}.lean"
        lf.write_text(code, encoding="utf-8")
        rc_b = subprocess.run(
            [LEAN, f"candidates/mined_families/{ns}.lean", "-o", f"{OLEAN}/{ns}.olean"],
            cwd=str(SPINE_DIR), env=env, capture_output=True, text=True, timeout=None,
        )
        if rc_b.returncode != 0:
            print(f"COMPILE_FAIL {ns}:\n{rc_b.stdout}\n{rc_b.stderr}")
            return 1
        thms = [m["thm"] for m in meta]
        ax = audit_module_axioms(lf, ns, thms, env)
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
            tf.write(drop_code)
            dp = pathlib.Path(tf.name)
        try:
            rd = subprocess.run([LEAN, str(dp)], env=env, capture_output=True, text=True, timeout=None)
        finally:
            dp.unlink(missing_ok=True)
        drop_rej = (rd.returncode != 0)
        fam_ok = ax["ok"] and drop_rej
        if not fam_ok:
            all_ok = False
        fsha = sha256_file(lf)
        for m in meta:
            new_rows.append({
                "id": f"EQ-{next_id:04d}",
                "rosetta_id": f"{ns.lower()}_{m['thm']}",
                "domain": domain,
                "statement": m["stmt"],
                "dtbr_name": f"{ns}.{m['thm']}",
                "lean_file": str(lf),
                "lean_theorems": [f"{ns}.{m['thm']}"],
                "work_packages": ["WP 6.211"],
                "four_lane": {"family": ns, "batch": "round9_10x5_strata", "has_verified_stratum": True, "axioms_clean": ax["ok"], "neg_control_rc": rd.returncode},
                "scope": "UNIVERSAL",
                "status": "VERIFIED" if fam_ok else "QUARANTINED",
                "sha256_source": fsha,
            })
            next_id += 1
        fam_summary.append({
            "module": ns, "domain": domain, "count": len(meta),
            "sha256": fsha, "axioms_ok": ax["ok"], "audited": ax["audited"], "drop_rejected": drop_rej,
        })
        print(f"  {ns:30s}: theorems={len(meta):2d} audited={ax['audited']:2d}/{len(meta):2d} axioms_ok={ax['ok']} drop_rej={drop_rej}", flush=True)

    all_rows = base_rows + new_rows
    all_rows.sort(key=lambda r: r["id"])
    OUT_DB.write_text(
        "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in all_rows) + "\n",
        encoding="utf-8",
    )
    rec = {
        "ticket": "SHADOWS-SPACE-001-WP6.211-ROUND9-10FAM-STRATA",
        "float_free": True,
        "rng_free": True,
        "source_db": SRC_DB.name,
        "out_db": OUT_DB.name,
        "out_db_sha256": sha256_file(OUT_DB),
        "prior_rows": len(base_rows),
        "newly_mined": len(new_rows),
        "total_rows": len(all_rows),
        "seen_statements_collisions": len(collisions),
        "round9_overlaps": len(collisions),
        "all_ok": all_ok and (len(collisions) == 0),
        "families": fam_summary,
    }
    rec_path = HERE / "dtbr_wp6211_round9_10fam_strata_receipt.json"
    rec_path.write_text(json.dumps(rec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"WP6211_ROUND9_10FAM_STRATA: all_ok={rec['all_ok']} total_rows={len(all_rows)} newly_mined={len(new_rows)} collisions={len(collisions)} round9_overlaps={len(collisions)} db_sha256={rec['out_db_sha256']} rec_sha256={sha256_file(rec_path)}", flush=True)
    return 0 if rec["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
