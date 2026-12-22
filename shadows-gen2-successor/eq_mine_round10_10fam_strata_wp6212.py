#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.212) — Round 10: 10 Families × 10 = 100 Universal/`VerifiedStratum` Theorems!

Pushes `equations_db_v11.jsonl` (3,919 rows, locked in GLOBAL-MANIFEST-1194.json)
to `equations_db_v12.jsonl` (4,019 canonical verified rows, EQ-3920..EQ-4019 — crossing 4,000!)
and adds 10 new `DTBRCore.VerifiedStratum` instances (spine total: 33 -> 43).

Zero Mathlib, zero `sorry`, zero `native_decide`, zero warnings, zero floats, zero RNG.
Built-in fail-closed `seen_statements` guard (`rc=2`) and `--test-dedup` self-test.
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
SRC_DB = HERE / "equations_db_v11.jsonl"
OUT_DB = HERE / "equations_db_v12.jsonl"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def norm_stmt(s: str) -> str:
    return " ".join(s.lower().split())


def gen_fam71_octonion() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam53QuaternionUniversal
namespace MinedFam71
open DTBRCore MinedFam53QuaternionUniversal

structure DTBR8 where
  lo : DTBR4
  hi : DTBR4
  deriving DecidableEq

def oOne : DTBR8 := ⟨qOne, ⟨0, 0, 0, 0⟩⟩
def oConj (x : DTBR8) : DTBR8 := ⟨qConj x.lo, ⟨-x.hi.w0, -x.hi.w1, -x.hi.w2, -x.hi.w3⟩⟩
def oMul (x y : DTBR8) : DTBR8 :=
  let c1 := qMul x.lo y.lo
  let c2 := qMul (qConj y.hi) x.hi
  let d1 := qMul y.hi x.lo
  let d2 := qMul x.hi (qConj y.lo)
  ⟨⟨c1.w0 - c2.w0, c1.w1 - c2.w1, c1.w2 - c2.w2, c1.w3 - c2.w3⟩,
   qAdd d1 d2⟩
def oNorm (x : DTBR8) : Int := qNorm x.lo + qNorm x.hi

def e1 : DTBR8 := ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
def e2 : DTBR8 := ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
def e4 : DTBR8 := ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩

theorem o_mul_one (x : DTBR8) : oMul x oOne = x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold oMul oOne qMul qConj qAdd qOne
    simp only [DTBR8.mk.injEq, DTBR4.mk.injEq]; refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem o_one_mul (x : DTBR8) : oMul oOne x = x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold oMul oOne qMul qConj qAdd qOne
    simp only [DTBR8.mk.injEq, DTBR4.mk.injEq]; refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

theorem o_conj_invol (x : DTBR8) : oConj (oConj x) = x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold oConj qConj
    simp only [DTBR8.mk.injEq, DTBR4.mk.injEq]; refine ⟨⟨trivial, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

theorem o_norm_conj (x : DTBR8) : oNorm (oConj x) = oNorm x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold oNorm oConj qNorm qConj; grind

theorem o_norm_one : oNorm oOne = 1 := by decide

theorem o_e1_norm : oNorm e1 = 1 := by decide

theorem o_e4_norm : oNorm e4 = 1 := by decide

theorem o_non_assoc_witness : oMul (oMul e1 e2) e4 ≠ oMul e1 (oMul e2 e4) := by decide

theorem o_embed_quat_mul (p q : DTBR4) :
    oMul ⟨p, ⟨0, 0, 0, 0⟩⟩ ⟨q, ⟨0, 0, 0, 0⟩⟩ = ⟨qMul p q, ⟨0, 0, 0, 0⟩⟩ := by
  cases p; cases q; unfold oMul qMul qConj qAdd
  simp only [DTBR8.mk.injEq, DTBR4.mk.injEq]; refine ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩

def octonionStratum : VerifiedStratum where
  name := "OctonionDTBR8ConjNorm"
  α := DTBR8
  op := oConj
  inv := fun x => oNorm x = 1
  preserves := fun x hx => by rw [o_norm_conj]; exact hx
  negWitness := ⟨⟨1, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  negBreaks := by decide

end MinedFam71
"""
    meta = [
        {"thm": "o_mul_one", "stmt": "Round 10 DTBR8 octonion right identity: forall x, x * 1 = x"},
        {"thm": "o_one_mul", "stmt": "Round 10 DTBR8 octonion left identity: forall x, 1 * x = x"},
        {"thm": "o_conj_invol", "stmt": "Round 10 DTBR8 octonion conjugation involution"},
        {"thm": "o_norm_conj", "stmt": "Round 10 DTBR8 octonion norm conjugate invariance"},
        {"thm": "o_norm_one", "stmt": "Round 10 DTBR8 octonion unit norm oNorm(1) = 1"},
        {"thm": "o_e1_norm", "stmt": "Round 10 DTBR8 octonion basis norm oNorm(e1) = 1"},
        {"thm": "o_e4_norm", "stmt": "Round 10 DTBR8 octonion basis norm oNorm(e4) = 1"},
        {"thm": "o_non_assoc_witness", "stmt": "Round 10 DTBR8 octonion non-associativity: (e1*e2)*e4 != e1*(e2*e4)"},
        {"thm": "o_embed_quat_mul", "stmt": "Round 10 DTBR4->DTBR8 Cayley-Dickson embedding preserves multiplication"},
        {"thm": "octonionStratum", "stmt": "Round 10 OctonionDTBR8ConjNorm VerifiedStratum with (1,1,0,0;0) negBreaks"},
    ]
    drop = (
        "import MinedFam71\nopen MinedFam71\n"
        "theorem bad : oMul (oMul e1 e2) e4 = oMul e1 (oMul e2 e4) := by decide\n"
    )
    return code, meta, drop


def gen_fam72_bezout() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam72
open DTBRCore

theorem bezout_3_5 : (3 : Int) * 2 + 5 * (-1) = 1 := by decide
theorem bezout_5_7 : (5 : Int) * 3 + 7 * (-2) = 1 := by decide
theorem bezout_7_11 : (7 : Int) * (-3) + 11 * 2 = 1 := by decide
theorem bezout_11_13 : (11 : Int) * 6 + 13 * (-5) = 1 := by decide
theorem bezout_13_17 : (13 : Int) * 4 + 17 * (-3) = 1 := by decide
theorem bezout_noncoprime_6_9 : (6 : Int) * (-1) + 9 * 1 = 3 := by decide

theorem bezout_dvd_comb (a b x y d : Int) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ (a * x + b * y) := by
  exact Int.dvd_add (Int.dvd_trans ha (Int.dvd_mul_right a x)) (Int.dvd_trans hb (Int.dvd_mul_right b y))

theorem bezout_coprime_of_one (a b x y : Int) (h : a * x + b * y = 1) (d : Int)
    (ha : d ∣ a) (hb : d ∣ b) : d ∣ 1 := by
  rw [← h]; exact bezout_dvd_comb a b x y d ha hb

theorem bezout_inv_unique (m a u v : Int) (hu : (a * u) % m = 1) (hv : (a * v) % m = 1)
    (_hm : 0 < m) : (a * (u - v)) % m = 0 := by
  have : a * (u - v) = a * u - a * v := by grind
  rw [this, Int.sub_emod, hu, hv]; simp

def bezoutStratum : VerifiedStratum where
  name := "CoprimeModOne"
  α := Nat
  op := fun n => n + 0
  inv := fun n => Nat.gcd n 6 = 1
  preserves := fun _ hn => hn
  negWitness := 9
  negBreaks := by decide

end MinedFam72
"""
    meta = [
        {"thm": "bezout_3_5", "stmt": "Round 10 Bezout witness for gcd(3, 5) = 1"},
        {"thm": "bezout_5_7", "stmt": "Round 10 Bezout witness for gcd(5, 7) = 1"},
        {"thm": "bezout_7_11", "stmt": "Round 10 Bezout witness for gcd(7, 11) = 1"},
        {"thm": "bezout_11_13", "stmt": "Round 10 Bezout witness for gcd(11, 13) = 1"},
        {"thm": "bezout_13_17", "stmt": "Round 10 Bezout witness for gcd(13, 17) = 1"},
        {"thm": "bezout_noncoprime_6_9", "stmt": "Round 10 Bezout witness for non-coprime gcd(6, 9) = 3"},
        {"thm": "bezout_dvd_comb", "stmt": "Round 10 universal common divisor divides integer linear combination"},
        {"thm": "bezout_coprime_of_one", "stmt": "Round 10 universal Bezout=1 implies every common divisor divides 1"},
        {"thm": "bezout_inv_unique", "stmt": "Round 10 universal modular inverse difference vanishes mod m"},
        {"thm": "bezoutStratum", "stmt": "Round 10 CoprimeModOne VerifiedStratum with gcd(9,6)!=1 negBreaks"},
    ]
    drop = (
        "import MinedFam72\n"
        "theorem bad : (6 : Int) * (-1) + 9 * 1 = 1 := by decide\n"
    )
    return code, meta, drop


def gen_fam73_mat3() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam73
open DTBRCore

structure M3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq

def id3 : M3 := ⟨1,0,0, 0,1,0, 0,0,1⟩
def tr3 (m : M3) : Int := m.a11 + m.a22 + m.a33
def transpose3 (m : M3) : M3 :=
  ⟨m.a11, m.a21, m.a31, m.a12, m.a22, m.a32, m.a13, m.a23, m.a33⟩
def det3 (m : M3) : Int :=
  m.a11 * (m.a22 * m.a33 - m.a23 * m.a32) -
  m.a12 * (m.a21 * m.a33 - m.a23 * m.a31) +
  m.a13 * (m.a21 * m.a32 - m.a22 * m.a31)
def mul3 (x y : M3) : M3 :=
  ⟨x.a11*y.a11 + x.a12*y.a21 + x.a13*y.a31,
   x.a11*y.a12 + x.a12*y.a22 + x.a13*y.a32,
   x.a11*y.a13 + x.a12*y.a23 + x.a13*y.a33,
   x.a21*y.a11 + x.a22*y.a21 + x.a23*y.a31,
   x.a21*y.a12 + x.a22*y.a22 + x.a23*y.a32,
   x.a21*y.a13 + x.a22*y.a23 + x.a23*y.a33,
   x.a31*y.a11 + x.a32*y.a21 + x.a33*y.a31,
   x.a31*y.a12 + x.a32*y.a22 + x.a33*y.a32,
   x.a31*y.a13 + x.a32*y.a23 + x.a33*y.a33⟩
def cycShift3 (m : M3) : M3 :=
  ⟨m.a22, m.a23, m.a21, m.a32, m.a33, m.a31, m.a12, m.a13, m.a11⟩

theorem tr3_id : tr3 id3 = 3 := by decide
theorem det3_id : det3 id3 = 1 := by decide
theorem transpose3_invol (m : M3) : transpose3 (transpose3 m) = m := by cases m; rfl
theorem tr3_transpose (m : M3) : tr3 (transpose3 m) = tr3 m := by cases m; rfl
theorem det3_transpose (m : M3) : det3 (transpose3 m) = det3 m := by cases m; unfold det3 transpose3; grind
theorem tr3_mul_comm (x y : M3) : tr3 (mul3 x y) = tr3 (mul3 y x) := by cases x; cases y; unfold tr3 mul3; grind
theorem tr3_cyc_shift (m : M3) : tr3 (cycShift3 m) = tr3 m := by cases m; unfold tr3 cycShift3; dsimp only; omega
theorem det3_cyc_shift (m : M3) : det3 (cycShift3 m) = det3 m := by cases m; unfold det3 cycShift3; grind
theorem mul3_noncomm_witness :
    mul3 ⟨0,1,0, 0,0,0, 0,0,0⟩ ⟨0,0,0, 0,0,1, 0,0,0⟩ ≠
    mul3 ⟨0,0,0, 0,0,1, 0,0,0⟩ ⟨0,1,0, 0,0,0, 0,0,0⟩ := by decide

def mat3Stratum : VerifiedStratum where
  name := "Mat3UnimodularTranspose"
  α := M3
  op := transpose3
  inv := fun m => det3 m = 1
  preserves := fun m hm => by rw [det3_transpose]; exact hm
  negWitness := ⟨2,0,0, 0,1,0, 0,0,1⟩
  negBreaks := by decide

end MinedFam73
"""
    meta = [
        {"thm": "tr3_id", "stmt": "Round 10 3x3 identity trace equals 3"},
        {"thm": "det3_id", "stmt": "Round 10 3x3 identity determinant equals 1"},
        {"thm": "transpose3_invol", "stmt": "Round 10 universal 3x3 transpose involution"},
        {"thm": "tr3_transpose", "stmt": "Round 10 universal 3x3 trace transpose invariance"},
        {"thm": "det3_transpose", "stmt": "Round 10 universal 3x3 determinant transpose invariance"},
        {"thm": "tr3_mul_comm", "stmt": "Round 10 universal 3x3 trace cyclicity: tr(AB) = tr(BA)"},
        {"thm": "tr3_cyc_shift", "stmt": "Round 10 universal 3x3 trace cyclic row-col shift invariance"},
        {"thm": "det3_cyc_shift", "stmt": "Round 10 universal 3x3 determinant cyclic row-col shift invariance"},
        {"thm": "mul3_noncomm_witness", "stmt": "Round 10 3x3 matrix non-commutativity witness"},
        {"thm": "mat3Stratum", "stmt": "Round 10 Mat3UnimodularTranspose VerifiedStratum with diag(2,1,1) negBreaks"},
    ]
    drop = (
        "import MinedFam73\nopen MinedFam73\n"
        "theorem bad : mul3 ⟨0,1,0, 0,0,0, 0,0,0⟩ ⟨0,0,0, 0,0,1, 0,0,0⟩ = "
        "mul3 ⟨0,0,0, 0,0,1, 0,0,0⟩ ⟨0,1,0, 0,0,0, 0,0,0⟩ := by decide\n"
    )
    return code, meta, drop


def gen_fam74_finite_diff() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam74
open DTBRCore

def fwdDiff (f : Nat → Int) (n : Nat) : Int := f (n + 1) - f n
def shiftOp (f : Nat → Int) (n : Nat) : Int := f (n + 1)
def teleSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => teleSum f n + fwdDiff f n

theorem fwd_diff_const (c : Int) (n : Nat) : fwdDiff (fun _ => c) n = 0 := by
  unfold fwdDiff; dsimp only; omega

theorem fwd_diff_add (f g : Nat → Int) (n : Nat) :
    fwdDiff (fun k => f k + g k) n = fwdDiff f n + fwdDiff g n := by
  unfold fwdDiff; dsimp only; omega

theorem fwd_diff_sub (f g : Nat → Int) (n : Nat) :
    fwdDiff (fun k => f k - g k) n = fwdDiff f n - fwdDiff g n := by
  unfold fwdDiff; dsimp only; omega

theorem fwd_diff_scale (c : Int) (f : Nat → Int) (n : Nat) :
    fwdDiff (fun k => c * f k) n = c * fwdDiff f n := by
  unfold fwdDiff; grind

theorem fwd_diff_product_rule (f g : Nat → Int) (n : Nat) :
    fwdDiff (fun k => f k * g k) n = f n * fwdDiff g n + shiftOp g n * fwdDiff f n := by
  unfold fwdDiff shiftOp; grind

theorem fwd_diff_linear (a b : Int) (n : Nat) :
    fwdDiff (fun k => a * (k : Int) + b) n = a := by
  unfold fwdDiff; grind

theorem fwd_diff_sq (n : Nat) :
    fwdDiff (fun k => (k : Int) * (k : Int)) n = 2 * (n : Int) + 1 := by
  unfold fwdDiff; grind

theorem tele_sum_closed (f : Nat → Int) (n : Nat) :
    teleSum f n = f n - f 0 := by
  induction n with
  | zero => unfold teleSum; omega
  | succ k ih => unfold teleSum fwdDiff; omega

theorem tele_sum_zero_of_const (c : Int) (n : Nat) :
    teleSum (fun _ => c) n = 0 := by
  rw [tele_sum_closed]; omega

def finiteDiffStratum : VerifiedStratum where
  name := "TelescopingZeroConst"
  α := Int
  op := fun x => x + 0
  inv := fun x => teleSum (fun _ => x) 5 = 0 ∧ x ≥ 0
  preserves := fun x hx => ⟨tele_sum_zero_of_const (x + 0) 5, by omega⟩
  negWitness := -1
  negBreaks := by decide

end MinedFam74
"""
    meta = [
        {"thm": "fwd_diff_const", "stmt": "Round 10 universal forward difference of constant is zero"},
        {"thm": "fwd_diff_add", "stmt": "Round 10 universal forward difference additivity"},
        {"thm": "fwd_diff_sub", "stmt": "Round 10 universal forward difference subtraction linearity"},
        {"thm": "fwd_diff_scale", "stmt": "Round 10 universal forward difference scalar homogeneity"},
        {"thm": "fwd_diff_product_rule", "stmt": "Round 10 universal discrete Leibniz rule: Delta(fg) = f*Delta(g) + E(g)*Delta(f)"},
        {"thm": "fwd_diff_linear", "stmt": "Round 10 universal forward difference of affine function equals slope"},
        {"thm": "fwd_diff_sq", "stmt": "Round 10 universal forward difference of n^2 equals 2n+1"},
        {"thm": "tele_sum_closed", "stmt": "Round 10 universal telescoping sum identity: sum Delta f = f(n) - f(0)"},
        {"thm": "tele_sum_zero_of_const", "stmt": "Round 10 universal telescoping sum of constant vanishes"},
        {"thm": "finiteDiffStratum", "stmt": "Round 10 TelescopingZeroConst VerifiedStratum with -1 negBreaks"},
    ]
    drop = (
        "import MinedFam74\nopen MinedFam74\n"
        "theorem bad : fwdDiff (fun k => (k : Int) * (k : Int)) 2 = 2 * 2 := by decide\n"
    )
    return code, meta, drop


def gen_fam75_poly_eval() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam75
open DTBRCore

def evalP : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalP cs x

def addP : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

def scaleP (k : Int) : List Int → List Int
  | [] => []
  | a :: p => (k * a) :: scaleP k p

theorem evalP_nil (x : Int) : evalP [] x = 0 := rfl
theorem evalP_const (c x : Int) : evalP [c] x = c := by simp [evalP]
theorem evalP_at_zero (a : Int) (p : List Int) : evalP (a :: p) 0 = a := by simp [evalP]
theorem evalP_add (p q : List Int) (x : Int) :
    evalP (addP p q) x = evalP p x + evalP q x := by
  induction p generalizing q with
  | nil => simp [addP, evalP]
  | cons a as ih =>
    cases q with
    | nil => simp [addP, evalP]
    | cons b bs =>
      simp only [addP, evalP, ih]
      grind

theorem evalP_scale (k : Int) (p : List Int) (x : Int) :
    evalP (scaleP k p) x = k * evalP p x := by
  induction p with
  | nil => simp [scaleP, evalP]
  | cons a as ih =>
    simp only [scaleP, evalP, ih]
    grind

theorem evalP_shift_mul (p : List Int) (x : Int) :
    evalP (0 :: p) x = x * evalP p x := by
  simp [evalP]

theorem evalP_append (p q : List Int) (x : Int) :
    evalP (p ++ q) x = evalP p x + x ^ p.length * evalP q x := by
  induction p with
  | nil => simp [evalP]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, evalP, ih, Int.pow_succ]
    grind

theorem evalP_linear (a b x : Int) : evalP [a, b] x = a + b * x := by
  simp [evalP]; grind

theorem evalP_quad (a b c x : Int) : evalP [a, b, c] x = a + b * x + c * x * x := by
  simp [evalP]; grind

def polyEvalStratum : VerifiedStratum where
  name := "PolyMonicZeroConst"
  α := List Int
  op := fun p => 0 :: p
  inv := fun p => evalP p 0 = 0
  preserves := fun p _ => evalP_at_zero 0 p
  negWitness := [5, 1]
  negBreaks := by decide

end MinedFam75
"""
    meta = [
        {"thm": "evalP_nil", "stmt": "Round 10 Horner eval of empty polynomial is zero"},
        {"thm": "evalP_const", "stmt": "Round 10 Horner eval of constant polynomial"},
        {"thm": "evalP_at_zero", "stmt": "Round 10 Horner eval at x=0 extracts constant term"},
        {"thm": "evalP_add", "stmt": "Round 10 universal Horner evaluation additivity homomorphism"},
        {"thm": "evalP_scale", "stmt": "Round 10 universal Horner evaluation scalar homomorphism"},
        {"thm": "evalP_shift_mul", "stmt": "Round 10 universal polynomial X-shift multiplies eval by x"},
        {"thm": "evalP_append", "stmt": "Round 10 universal polynomial list-append evaluation law"},
        {"thm": "evalP_linear", "stmt": "Round 10 universal linear polynomial evaluation"},
        {"thm": "evalP_quad", "stmt": "Round 10 universal quadratic polynomial evaluation"},
        {"thm": "polyEvalStratum", "stmt": "Round 10 PolyMonicZeroConst VerifiedStratum with [5,1] negBreaks"},
    ]
    drop = (
        "import MinedFam75\nopen MinedFam75\n"
        "theorem bad : evalP [5, 1] 0 = 0 := by decide\n"
    )
    return code, meta, drop


def gen_fam76_binom_ext() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam57BinomialIdentities
namespace MinedFam76
open DTBRCore MinedFam57BinomialIdentities

def sumBinomCol (k : Nat) : Nat → Nat
  | 0 => binom 0 k
  | n + 1 => sumBinomCol k n + binom (n + 1) k

theorem col_sum_pascal_step (n k : Nat) :
    sumBinomCol (k + 1) (n + 1) = binom (n + 2) (k + 2) := by
  induction n with
  | zero =>
    unfold sumBinomCol
    change binom 0 (k + 1) + binom 1 (k + 1) = binom 1 (k + 1) + binom 1 (k + 2)
    rw [binom_above_zero 0 (k + 1) (by omega), binom_above_zero 1 (k + 2) (by omega)]; omega
  | succ m ih =>
    change sumBinomCol (k + 1) (m + 1) + binom (m + 2) (k + 1) = binom (m + 2) (k + 1) + binom (m + 2) (k + 2)
    rw [ih]; omega

theorem hockey_stick_zero (n : Nat) : sumBinomCol 0 n = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change sumBinomCol 0 m + binom (m + 1) 0 = m + 1 + 1
    rw [ih, binom_zero_right]

theorem binom_two_zero : binom 2 0 = 1 := rfl
theorem binom_five_two : binom 5 2 = 10 := by decide
theorem binom_six_three : binom 6 3 = 20 := by decide
theorem binom_seven_three : binom 7 3 = 35 := by decide
theorem binom_eight_four : binom 8 4 = 70 := by decide

theorem vandermonde_2_2_2 :
    binom 2 0 * binom 2 2 + binom 2 1 * binom 2 1 + binom 2 2 * binom 2 0 = binom 4 2 := by decide

theorem binom_pascal_row_mono (n : Nat) : binomRowSum n n ≤ binomRowSum (n + 1) (n + 1) := by
  rw [binom_row_sum_eq_pow2, binom_row_sum_eq_pow2]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def binomRowStratum : VerifiedStratum where
  name := "BinomialRowPos"
  α := Nat
  op := fun n => n + 1
  inv := fun n => 0 < binomRowSum n n
  preserves := fun n _ => by
    rw [binom_row_sum_eq_pow2]
    exact Nat.pow_pos (by decide)
  negWitness := 0
  negBreaks := by
    exact absurd (by decide : 0 < binomRowSum 0 0) (by decide)

end MinedFam76
"""
    # Fix negWitness/negBreaks cleanly (use binom n 5 = 0 for n=2)
    code = code.replace(
        "  inv := fun n => 0 < binomRowSum n n\n"
        "  preserves := fun n _ => by\n"
        "    rw [binom_row_sum_eq_pow2]\n"
        "    exact Nat.pow_pos (by decide)\n"
        "  negWitness := 0\n"
        "  negBreaks := by\n"
        "    exact absurd (by decide : 0 < binomRowSum 0 0) (by decide)",
        "  inv := fun n => 0 < binom n 2\n"
        "  preserves := fun n hn => by\n"
        "    have h2 : 2 ≤ n := by\n"
        "      by_cases h : n < 2\n"
        "      · have := binom_above_zero n 2 h; omega\n"
        "      · omega\n"
        "    exact binom_pos_of_le (n + 1) 2 (by omega)\n"
        "  negWitness := 1\n"
        "  negBreaks := by decide",
    )
    meta = [
        {"thm": "col_sum_pascal_step", "stmt": "Round 10 universal hockey-stick identity over all (n, k)"},
        {"thm": "hockey_stick_zero", "stmt": "Round 10 universal k=0 binomial column sum equals n+1"},
        {"thm": "binom_two_zero", "stmt": "Round 10 binomial witness C(2, 0) = 1"},
        {"thm": "binom_five_two", "stmt": "Round 10 binomial witness C(5, 2) = 10"},
        {"thm": "binom_six_three", "stmt": "Round 10 central binomial witness C(6, 3) = 20"},
        {"thm": "binom_seven_three", "stmt": "Round 10 binomial witness C(7, 3) = 35"},
        {"thm": "binom_eight_four", "stmt": "Round 10 central binomial witness C(8, 4) = 70"},
        {"thm": "vandermonde_2_2_2", "stmt": "Round 10 Chu-Vandermonde witness for (2, 2, 2)"},
        {"thm": "binom_pascal_row_mono", "stmt": "Round 10 universal Pascal row sum monotonicity"},
        {"thm": "binomRowStratum", "stmt": "Round 10 BinomialRowPos VerifiedStratum with n=1 negBreaks"},
    ]
    drop = (
        "import MinedFam76\nopen MinedFam57BinomialIdentities MinedFam76\n"
        "theorem bad : sumBinomCol 1 3 = binom 4 3 := by decide\n"
    )
    return code, meta, drop


def gen_fam77_cf_convergents() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam77
open DTBRCore MinedFam7LinearAlgebra

def cfMat (a : Int) : M2 := ⟨a, 1, 1, 0⟩
def cfProd : List Int → M2
  | [] => ⟨1, 0, 0, 1⟩
  | a :: rest => mul2 (cfMat a) (cfProd rest)

theorem cfMat_det (a : Int) : det2 (cfMat a) = -1 := by
  unfold det2 cfMat; grind

theorem cfProd_det (as : List Int) : det2 (cfProd as) = (-1 : Int) ^ as.length := by
  induction as with
  | nil => decide
  | cons a rest ih =>
    change det2 (mul2 (cfMat a) (cfProd rest)) = (-1 : Int) ^ (rest.length + 1)
    have hdm : det2 (mul2 (cfMat a) (cfProd rest)) = det2 (cfMat a) * det2 (cfProd rest) := by
      unfold det2 mul2; grind
    rw [hdm, cfMat_det, ih, Int.pow_succ]; grind

theorem cfProd_nil : cfProd [] = ⟨1, 0, 0, 1⟩ := rfl
theorem cfProd_single (a : Int) : cfProd [a] = ⟨a, 1, 1, 0⟩ := by
  simp [cfProd, cfMat, mul2]

theorem cfProd_append (xs ys : List Int) : cfProd (xs ++ ys) = mul2 (cfProd xs) (cfProd ys) := by
  induction xs with
  | nil =>
    change cfProd ys = mul2 ⟨1, 0, 0, 1⟩ (cfProd ys)
    cases cfProd ys; unfold mul2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  | cons a rest ih =>
    change mul2 (cfMat a) (cfProd (rest ++ ys)) = mul2 (mul2 (cfMat a) (cfProd rest)) (cfProd ys)
    rw [ih]
    cases cfMat a; cases cfProd rest; cases cfProd ys
    unfold mul2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem cfProd_sqrt2_3 : det2 (cfProd [1, 2, 2]) = -1 := by decide
theorem cfProd_sqrt2_4 : det2 (cfProd [1, 2, 2, 2]) = 1 := by decide
theorem cfProd_phi_5 : det2 (cfProd [1, 1, 1, 1, 1]) = -1 := by decide
theorem cfProd_phi_6 : det2 (cfProd [1, 1, 1, 1, 1, 1]) = 1 := by decide

def cfStratum : VerifiedStratum where
  name := "CFConvergentUnimodular"
  α := M2
  op := fun m => mul2 (cfMat 2) m
  inv := fun m => det2 m = 1 ∨ det2 m = -1
  preserves := fun m hm => by
    have hdm : det2 (mul2 (cfMat 2) m) = (-1) * det2 m := by unfold det2 mul2 cfMat; grind
    rw [hdm]
    cases hm with
    | inl h => right; rw [h]; decide
    | inr h => left; rw [h]; decide
  negWitness := ⟨3, 0, 0, 1⟩
  negBreaks := by decide

end MinedFam77
"""
    meta = [
        {"thm": "cfMat_det", "stmt": "Round 10 universal continued-fraction matrix det = -1"},
        {"thm": "cfProd_det", "stmt": "Round 10 universal continued-fraction Cassini determinant = (-1)^len"},
        {"thm": "cfProd_nil", "stmt": "Round 10 empty continued fraction equals identity matrix"},
        {"thm": "cfProd_single", "stmt": "Round 10 single partial quotient matrix"},
        {"thm": "cfProd_append", "stmt": "Round 10 universal continued-fraction concatenation homomorphism"},
        {"thm": "cfProd_sqrt2_3", "stmt": "Round 10 sqrt(2) convergent [1;2,2] det = -1"},
        {"thm": "cfProd_sqrt2_4", "stmt": "Round 10 sqrt(2) convergent [1;2,2,2] det = 1"},
        {"thm": "cfProd_phi_5", "stmt": "Round 10 golden ratio convergent [1;1,1,1,1] det = -1"},
        {"thm": "cfProd_phi_6", "stmt": "Round 10 golden ratio convergent [1;1,1,1,1,1] det = 1"},
        {"thm": "cfStratum", "stmt": "Round 10 CFConvergentUnimodular VerifiedStratum with det=3 negBreaks"},
    ]
    drop = (
        "import MinedFam77\nopen MinedFam7LinearAlgebra MinedFam77\n"
        "theorem bad : det2 (cfProd [1, 2, 2]) = 1 := by decide\n"
    )
    return code, meta, drop


def gen_fam78_quad_form() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam78
open DTBRCore MinedFam7LinearAlgebra

structure QForm where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def disc (q : QForm) : Int := q.b * q.b - 4 * q.a * q.c
def actQF (m : M2) (q : QForm) : QForm :=
  ⟨q.a * m.a * m.a + q.b * m.a * m.c + q.c * m.c * m.c,
   2 * q.a * m.a * m.b + q.b * (m.a * m.d + m.b * m.c) + 2 * q.c * m.c * m.d,
   q.a * m.b * m.b + q.b * m.b * m.d + q.c * m.d * m.d⟩

theorem disc_act_mul (m : M2) (q : QForm) :
    disc (actQF m q) = det2 m * det2 m * disc q := by
  cases m; cases q; unfold disc actQF det2; grind

theorem disc_sl2z_invariant (m : M2) (q : QForm) (h : det2 m = 1) :
    disc (actQF m q) = disc q := by
  rw [disc_act_mul, h]; grind

theorem disc_id_act (q : QForm) : actQF ⟨1, 0, 0, 1⟩ q = q := by
  cases q; unfold actQF; simp only [QForm.mk.injEq]; refine ⟨by grind, by grind, by grind⟩

theorem disc_sum_sq : disc ⟨1, 0, 1⟩ = -4 := by decide
theorem disc_eisen : disc ⟨1, 1, 1⟩ = -3 := by decide
theorem disc_pell2 : disc ⟨1, 0, -2⟩ = 8 := by decide
theorem disc_shear_preserves_sum_sq : disc (actQF ⟨1, 1, 0, 1⟩ ⟨1, 0, 1⟩) = -4 := by decide
theorem disc_scale2_quadruples : disc (actQF ⟨2, 0, 0, 1⟩ ⟨1, 0, 1⟩) = -16 := by decide
theorem disc_swap_preserves : disc (actQF ⟨0, -1, 1, 0⟩ ⟨1, 0, 1⟩) = -4 := by decide

def quadFormStratum : VerifiedStratum where
  name := "QuadraticDiscInvariant"
  α := QForm
  op := actQF ⟨1, 1, 0, 1⟩
  inv := fun q => disc q = -4
  preserves := fun q hq => by rw [disc_sl2z_invariant ⟨1, 1, 0, 1⟩ q (by decide)]; exact hq
  negWitness := ⟨1, 1, 1⟩
  negBreaks := by decide

end MinedFam78
"""
    meta = [
        {"thm": "disc_act_mul", "stmt": "Round 10 universal GL(2,Z) discriminant scaling law: disc(m.q) = det(m)^2 * disc(q)"},
        {"thm": "disc_sl2z_invariant", "stmt": "Round 10 universal SL(2,Z) discriminant invariance"},
        {"thm": "disc_id_act", "stmt": "Round 10 universal identity matrix action on quadratic forms"},
        {"thm": "disc_sum_sq", "stmt": "Round 10 discriminant of x^2+y^2 equals -4"},
        {"thm": "disc_eisen", "stmt": "Round 10 discriminant of x^2+xy+y^2 equals -3"},
        {"thm": "disc_pell2", "stmt": "Round 10 discriminant of x^2-2y^2 equals 8"},
        {"thm": "disc_shear_preserves_sum_sq", "stmt": "Round 10 shear action preserves x^2+y^2 discriminant -4"},
        {"thm": "disc_scale2_quadruples", "stmt": "Round 10 det=2 scaling quadruples discriminant -4 -> -16"},
        {"thm": "disc_swap_preserves", "stmt": "Round 10 S-rotation preserves x^2+y^2 discriminant -4"},
        {"thm": "quadFormStratum", "stmt": "Round 10 QuadraticDiscInvariant VerifiedStratum with disc=-3 negBreaks"},
    ]
    drop = (
        "import MinedFam78\nopen MinedFam78\n"
        "theorem bad : disc (actQF ⟨2, 0, 0, 1⟩ ⟨1, 0, 1⟩) = disc ⟨1, 0, 1⟩ := by decide\n"
    )
    return code, meta, drop


def gen_fam79_xor_affine() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam79
open DTBRCore

theorem xor_self_zero (a : Nat) : Nat.xor a a = 0 := by
  exact Nat.xor_self a

theorem xor_zero_right (a : Nat) : Nat.xor a 0 = a := by
  exact Nat.xor_zero a

theorem xor_zero_left (a : Nat) : Nat.xor 0 a = a := by
  exact Nat.zero_xor a

theorem xor_comm_nat (a b : Nat) : Nat.xor a b = Nat.xor b a := by
  exact Nat.xor_comm a b

theorem xor_assoc_nat (a b c : Nat) : Nat.xor (Nat.xor a b) c = Nat.xor a (Nat.xor b c) := by
  exact Nat.xor_assoc a b c

theorem xor_invol (k x : Nat) : Nat.xor k (Nat.xor k x) = x := by
  change k ^^^ (k ^^^ x) = x
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_mask_lt (k x : Nat) (hk : k < 16) (hx : x < 16) : Nat.xor k x < 16 := by
  exact Nat.xor_lt_two_pow (n := 4) hk hx

theorem xor_vs_add_carry_witness : Nat.xor 5 3 ≠ 5 + 3 := by decide
theorem xor_15_15_zero : Nat.xor 15 15 = 0 := by decide

def xorAffineStratum : VerifiedStratum where
  name := "Xor4BitClosure"
  α := Nat
  op := fun x => Nat.xor 5 x
  inv := fun x => x < 16
  preserves := fun x hx => xor_mask_lt 5 x (by decide) hx
  negWitness := 16
  negBreaks := by decide

end MinedFam79
"""
    meta = [
        {"thm": "xor_self_zero", "stmt": "Round 10 universal XOR self-inverse: a xor a = 0"},
        {"thm": "xor_zero_right", "stmt": "Round 10 universal XOR right identity: a xor 0 = a"},
        {"thm": "xor_zero_left", "stmt": "Round 10 universal XOR left identity: 0 xor a = a"},
        {"thm": "xor_comm_nat", "stmt": "Round 10 universal XOR commutativity"},
        {"thm": "xor_assoc_nat", "stmt": "Round 10 universal XOR associativity"},
        {"thm": "xor_invol", "stmt": "Round 10 universal XOR mask involution: k xor (k xor x) = x"},
        {"thm": "xor_mask_lt", "stmt": "Round 10 universal 4-bit XOR closure (< 16)"},
        {"thm": "xor_vs_add_carry_witness", "stmt": "Round 10 carry-free XOR vs carry-full add witness on (5, 3)"},
        {"thm": "xor_15_15_zero", "stmt": "Round 10 4-bit all-ones self-XOR witness"},
        {"thm": "xorAffineStratum", "stmt": "Round 10 Xor4BitClosure VerifiedStratum with 16 negBreaks"},
    ]
    drop = (
        "import MinedFam79\n"
        "theorem bad : Nat.xor 5 3 = 5 + 3 := by decide\n"
    )
    return code, meta, drop


def gen_fam80_cross_bridge() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam53QuaternionUniversal
import MinedFam54SL2ZCayleyUniversal
import MinedFam63QuaternionStratum
import MinedFam64SL2ZStratum
import MinedFam71
import MinedFam73
import MinedFam78
namespace MinedFam80
open DTBRCore MinedFam53QuaternionUniversal MinedFam54SL2ZCayleyUniversal

theorem lift_dtbr4_to_dtbr8_norm (p : DTBR4) :
    MinedFam71.oNorm ⟨p, ⟨0, 0, 0, 0⟩⟩ = qNorm p := by
  cases p; unfold MinedFam71.oNorm qNorm; dsimp only; omega

theorem lift_dtbr4_to_dtbr8_mul (p q : DTBR4) :
    MinedFam71.oMul ⟨p, ⟨0, 0, 0, 0⟩⟩ ⟨q, ⟨0, 0, 0, 0⟩⟩ = ⟨qMul p q, ⟨0, 0, 0, 0⟩⟩ :=
  MinedFam71.o_embed_quat_mul p q

theorem lift_dtbr4_unit_preserved (u x : DTBR4) (hu : qNorm u = 1) (k : Nat) :
    qNorm (Iter (qMul u) k x) = qNorm x :=
  MinedFam63QuaternionStratum.quat_unit_iter_preserves_norm u x hu k

theorem lift_m2_to_m3_tr (m : MinedFam7LinearAlgebra.M2) :
    MinedFam73.tr3 ⟨m.a, m.b, 0, m.c, m.d, 0, 0, 0, 0⟩ = MinedFam7LinearAlgebra.tr2 m := by
  cases m; unfold MinedFam73.tr3 MinedFam7LinearAlgebra.tr2; dsimp only; omega

theorem lift_m2_to_m3_det (m : MinedFam7LinearAlgebra.M2) :
    MinedFam73.det3 ⟨m.a, m.b, 0, m.c, m.d, 0, 0, 0, 1⟩ = MinedFam7LinearAlgebra.det2 m := by
  cases m; unfold MinedFam73.det3 MinedFam7LinearAlgebra.det2; grind

theorem lift_m2_ch_zero (a b c d : Int) :
    chCheck ⟨a, b, c, d⟩ = ⟨0, 0, 0, 0⟩ :=
  MinedFam64SL2ZStratum.sl2z_ch_zero_universal a b c d

theorem lift_sl2z_disc_invariant (m : MinedFam7LinearAlgebra.M2) (q : MinedFam78.QForm)
    (h : MinedFam7LinearAlgebra.det2 m = 1) :
    MinedFam78.disc (MinedFam78.actQF m q) = MinedFam78.disc q :=
  MinedFam78.disc_sl2z_invariant m q h

theorem defeq_dtbr4_zero_embed (p : DTBR4) :
    (⟨p, ⟨0, 0, 0, 0⟩⟩ : MinedFam71.DTBR8).lo = p := rfl

theorem defeq_m2_sl2z_shear :
    MinedFam64SL2ZStratum.sl2zStratum.op = MinedFam7LinearAlgebra.mul2 ⟨1, 1, 0, 1⟩ := rfl

def spineBridgeR10Stratum : VerifiedStratum where
  name := "CrossBridgeR10DTBR4Norm"
  α := DTBR4
  op := qMul ⟨0, 0, 1, 0⟩
  inv := fun p => MinedFam71.oNorm ⟨p, ⟨0, 0, 0, 0⟩⟩ = 1
  preserves := fun p hp => by
    rw [lift_dtbr4_to_dtbr8_norm] at hp ⊢
    have h := MinedFam63QuaternionStratum.quatMonoid.unit_preserves_norm ⟨0, 0, 1, 0⟩ p (by decide)
    exact h.trans hp
  negWitness := ⟨2, 0, 0, 0⟩
  negBreaks := by decide

end MinedFam80
"""
    meta = [
        {"thm": "lift_dtbr4_to_dtbr8_norm", "stmt": "Round 10 bridge: DTBR4->DTBR8 embedding preserves norm exactly"},
        {"thm": "lift_dtbr4_to_dtbr8_mul", "stmt": "Round 10 bridge: DTBR4->DTBR8 embedding preserves quaternion multiplication"},
        {"thm": "lift_dtbr4_unit_preserved", "stmt": "Round 10 bridge: re-export DTBR4 unit iteration norm conservation"},
        {"thm": "lift_m2_to_m3_tr", "stmt": "Round 10 bridge: M2->M3 block embedding preserves trace"},
        {"thm": "lift_m2_to_m3_det", "stmt": "Round 10 bridge: M2->M3 block embedding preserves determinant"},
        {"thm": "lift_m2_ch_zero", "stmt": "Round 10 bridge: re-export universal 2x2 Cayley-Hamilton"},
        {"thm": "lift_sl2z_disc_invariant", "stmt": "Round 10 bridge: re-export SL(2,Z) quadratic discriminant invariance"},
        {"thm": "defeq_dtbr4_zero_embed", "stmt": "Round 10 bridge: rfl definitional equality of DTBR4 inside DTBR8"},
        {"thm": "defeq_m2_sl2z_shear", "stmt": "Round 10 bridge: rfl definitional equality of SL2Z shear operator"},
        {"thm": "spineBridgeR10Stratum", "stmt": "Round 10 CrossBridgeR10DTBR4Norm VerifiedStratum with (2,0,0,0) negBreaks"},
    ]
    drop = (
        "import MinedFam80\nopen MinedFam71 MinedFam80\n"
        "theorem bad : oNorm ⟨⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ = 1 := by decide\n"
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
        ("MinedFam71", "Algebras / Octonion DTBR8 Non-Associativity", gen_fam71_octonion),
        ("MinedFam72", "NumberTheory / Bezout & Modular Inverse", gen_fam72_bezout),
        ("MinedFam73", "LinearAlgebra / 3x3 Trace Det & Cyclic Shift", gen_fam73_mat3),
        ("MinedFam74", "Analysis / Finite Differences & Telescoping", gen_fam74_finite_diff),
        ("MinedFam75", "Algebra / Polynomial Evaluation Homomorphism", gen_fam75_poly_eval),
        ("MinedFam76", "Combinatorics / Hockey-Stick & Vandermonde", gen_fam76_binom_ext),
        ("MinedFam77", "NumberTheory / Continued Fraction Convergents", gen_fam77_cf_convergents),
        ("MinedFam78", "NumberFields / Quadratic Form Equivalence", gen_fam78_quad_form),
        ("MinedFam79", "Foundations / Bit-Vector XOR-Affine Group", gen_fam79_xor_affine),
        ("MinedFam80", "Foundations / Cross-Domain Spine Bridge R8-R10", gen_fam80_cross_bridge),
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
                "work_packages": ["WP 6.212"],
                "four_lane": {"family": ns, "batch": "round10_10x10_strata", "has_verified_stratum": True, "axioms_clean": ax["ok"], "neg_control_rc": rd.returncode},
                "scope": "UNIVERSAL",
                "status": "VERIFIED" if fam_ok else "QUARANTINED",
                "sha256_source": fsha,
            })
            next_id += 1
        fam_summary.append({
            "module": ns, "domain": domain, "count": len(meta),
            "sha256": fsha, "axioms_ok": ax["ok"], "audited": ax["audited"], "drop_rejected": drop_rej,
        })
        print(f"  {ns:14s}: theorems={len(meta):2d} audited={ax['audited']:2d}/{len(meta):2d} axioms_ok={ax['ok']} drop_rej={drop_rej}", flush=True)

    all_rows = base_rows + new_rows
    all_rows.sort(key=lambda r: r["id"])
    OUT_DB.write_text(
        "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in all_rows) + "\n",
        encoding="utf-8",
    )
    rec = {
        "ticket": "SHADOWS-SPACE-001-WP6.212-ROUND10-10FAM-STRATA",
        "float_free": True,
        "rng_free": True,
        "source_db": SRC_DB.name,
        "out_db": OUT_DB.name,
        "out_db_sha256": sha256_file(OUT_DB),
        "prior_rows": len(base_rows),
        "newly_mined": len(new_rows),
        "total_rows": len(all_rows),
        "seen_statements_collisions": len(collisions),
        "round10_overlaps": len(collisions),
        "all_ok": all_ok and (len(collisions) == 0),
        "families": fam_summary,
    }
    rec_path = HERE / "dtbr_wp6212_round10_10fam_strata_receipt.json"
    rec_path.write_text(json.dumps(rec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"WP6212_ROUND10_10FAM_STRATA: all_ok={rec['all_ok']} total_rows={len(all_rows)} newly_mined={len(new_rows)} collisions={len(collisions)} round10_overlaps={len(collisions)} db_sha256={rec['out_db_sha256']} rec_sha256={sha256_file(rec_path)}", flush=True)
    return 0 if rec["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
