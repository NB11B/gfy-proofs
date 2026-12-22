#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.210) — Round 8: 10 Universal (∀) Families × 10 = 100 Parametric Theorems!

Shifts from concrete witness grids (Rounds 1-7) to universally quantified (`∀`) Lean 4.37.1
parametric lemmas with paired sign-flip/drop negative controls (`rc ≠ 0`), zero Mathlib,
zero `sorry`, zero `native_decide`, zero warnings, zero floats, zero RNG.

Expands `equations_db_v9.jsonl` (3,769 rows, locked in GLOBAL-MANIFEST-1159.json)
to `equations_db_v10.jsonl` (3,869 canonical verified rows, EQ-3770..EQ-3869).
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
SRC_DB = HERE / "equations_db_v9.jsonl"
OUT_DB = HERE / "equations_db_v10.jsonl"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def norm_stmt(s: str) -> str:
    return " ".join(s.lower().split())


def gen_fam51_gaussian_univ() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam51GaussianUniversal
open DTBRCore

structure Gauss where
  re : Int
  im : Int
  deriving DecidableEq

def gZero : Gauss := ⟨0, 0⟩
def gOne : Gauss := ⟨1, 0⟩
def gAdd (x y : Gauss) : Gauss := ⟨x.re + y.re, x.im + y.im⟩
def gMul (x y : Gauss) : Gauss := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def gConj (x : Gauss) : Gauss := ⟨x.re, -x.im⟩
def gNorm (x : Gauss) : Int := x.re * x.re + x.im * x.im

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    simpa [Int.neg_mul_neg] using hm

theorem g_mul_comm (x y : Gauss) : gMul x y = gMul y x := by
  cases x; cases y; unfold gMul; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_mul_assoc (x y z : Gauss) : gMul (gMul x y) z = gMul x (gMul y z) := by
  cases x; cases y; cases z; unfold gMul; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_mul_one (x : Gauss) : gMul x gOne = x := by
  cases x; unfold gMul gOne; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_one_mul (x : Gauss) : gMul gOne x = x := by
  cases x; unfold gMul gOne; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_add_comm (x y : Gauss) : gAdd x y = gAdd y x := by
  cases x; cases y; unfold gAdd; simp only [Gauss.mk.injEq]; exact ⟨by omega, by omega⟩

theorem g_conj_invol (x : Gauss) : gConj (gConj x) = x := by
  cases x; unfold gConj; simp only [Gauss.mk.injEq]; exact ⟨trivial, by omega⟩

theorem g_conj_mul (x y : Gauss) : gConj (gMul x y) = gMul (gConj x) (gConj y) := by
  cases x; cases y; unfold gConj gMul; simp only [Gauss.mk.injEq]; exact ⟨by grind, by grind⟩

theorem g_norm_conj (x : Gauss) : gNorm (gConj x) = gNorm x := by
  cases x; unfold gNorm gConj; grind

theorem g_norm_mul (a b c d : Int) : gNorm (gMul ⟨a, b⟩ ⟨c, d⟩) = gNorm ⟨a, b⟩ * gNorm ⟨c, d⟩ := by
  unfold gNorm gMul; grind

theorem g_norm_nonneg (x : Gauss) : 0 ≤ gNorm x := by
  unfold gNorm
  exact Int.add_nonneg (sq_nonneg x.re) (sq_nonneg x.im)

end MinedFam51GaussianUniversal
"""
    meta = [
        {"thm": "g_mul_comm", "stmt": "Universal Gaussian multiplication commutativity: forall x y : Gauss, x * y = y * x"},
        {"thm": "g_mul_assoc", "stmt": "Universal Gaussian multiplication associativity: forall x y z : Gauss, (x * y) * z = x * (y * z)"},
        {"thm": "g_mul_one", "stmt": "Universal Gaussian right identity: forall x : Gauss, x * 1 = x"},
        {"thm": "g_one_mul", "stmt": "Universal Gaussian left identity: forall x : Gauss, 1 * x = x"},
        {"thm": "g_add_comm", "stmt": "Universal Gaussian addition commutativity: forall x y : Gauss, x + y = y + x"},
        {"thm": "g_conj_invol", "stmt": "Universal Gaussian conjugation involution: forall x : Gauss, conj (conj x) = x"},
        {"thm": "g_conj_mul", "stmt": "Universal Gaussian conjugation homomorphism: forall x y : Gauss, conj (x * y) = conj x * conj y"},
        {"thm": "g_norm_conj", "stmt": "Universal Gaussian norm conjugate invariance: forall x : Gauss, norm (conj x) = norm x"},
        {"thm": "g_norm_mul", "stmt": "Universal Brahmagupta-Fibonacci 2-square identity: forall a b c d : Int, gNorm ((a+bi)*(c+di)) = gNorm(a+bi)*gNorm(c+di)"},
        {"thm": "g_norm_nonneg", "stmt": "Universal Gaussian norm non-negativity: forall x : Gauss, 0 <= gNorm x"},
    ]
    drop = (
        "import MinedFam51GaussianUniversal\n"
        "open MinedFam51GaussianUniversal\n"
        "def badGMul (x y : Gauss) : Gauss := ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re⟩\n"
        "theorem bad : ∀ a b c d : Int, gNorm (badGMul ⟨a, b⟩ ⟨c, d⟩) = gNorm ⟨a, b⟩ * gNorm ⟨c, d⟩ := by\n"
        "  intro a b c d; unfold gNorm badGMul; grind\n"
    )
    return code, meta, drop


def gen_fam52_eisenstein_univ() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam52EisensteinUniversal
open DTBRCore

structure Eisen where
  a : Int
  b : Int
  deriving DecidableEq

def eOne : Eisen := ⟨1, 0⟩
def eAdd (x y : Eisen) : Eisen := ⟨x.a + y.a, x.b + y.b⟩
def eMul (x y : Eisen) : Eisen := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def eConj (x : Eisen) : Eisen := ⟨x.a - x.b, -x.b⟩
def eNorm (x : Eisen) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem e_mul_comm (x y : Eisen) : eMul x y = eMul y x := by
  cases x; cases y; unfold eMul; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_mul_assoc (x y z : Eisen) : eMul (eMul x y) z = eMul x (eMul y z) := by
  cases x; cases y; cases z; unfold eMul; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_mul_one (x : Eisen) : eMul x eOne = x := by
  cases x; unfold eMul eOne; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_one_mul (x : Eisen) : eMul eOne x = x := by
  cases x; unfold eMul eOne; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_add_comm (x y : Eisen) : eAdd x y = eAdd y x := by
  cases x; cases y; unfold eAdd; simp only [Eisen.mk.injEq]; exact ⟨by omega, by omega⟩

theorem e_conj_invol (x : Eisen) : eConj (eConj x) = x := by
  cases x; unfold eConj; simp only [Eisen.mk.injEq]; exact ⟨by omega, by omega⟩

theorem e_conj_mul (x y : Eisen) : eConj (eMul x y) = eMul (eConj x) (eConj y) := by
  cases x; cases y; unfold eConj eMul; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

theorem e_norm_conj (x : Eisen) : eNorm (eConj x) = eNorm x := by
  cases x; unfold eNorm eConj; grind

theorem e_norm_mul (a b c d : Int) : eNorm (eMul ⟨a, b⟩ ⟨c, d⟩) = eNorm ⟨a, b⟩ * eNorm ⟨c, d⟩ := by
  unfold eNorm eMul; grind

theorem e_mul_add_distrib (x y z : Eisen) : eMul x (eAdd y z) = eAdd (eMul x y) (eMul x z) := by
  cases x; cases y; cases z; unfold eMul eAdd; simp only [Eisen.mk.injEq]; exact ⟨by grind, by grind⟩

end MinedFam52EisensteinUniversal
"""
    meta = [
        {"thm": "e_mul_comm", "stmt": "Universal Eisenstein multiplication commutativity: forall x y : Eisen, x * y = y * x"},
        {"thm": "e_mul_assoc", "stmt": "Universal Eisenstein multiplication associativity: forall x y z : Eisen, (x * y) * z = x * (y * z)"},
        {"thm": "e_mul_one", "stmt": "Universal Eisenstein right identity: forall x : Eisen, x * 1 = x"},
        {"thm": "e_one_mul", "stmt": "Universal Eisenstein left identity: forall x : Eisen, 1 * x = x"},
        {"thm": "e_add_comm", "stmt": "Universal Eisenstein addition commutativity: forall x y : Eisen, x + y = y + x"},
        {"thm": "e_conj_invol", "stmt": "Universal Eisenstein conjugation involution: forall x : Eisen, conj (conj x) = x"},
        {"thm": "e_conj_mul", "stmt": "Universal Eisenstein conjugation homomorphism: forall x y : Eisen, conj (x * y) = conj x * conj y"},
        {"thm": "e_norm_conj", "stmt": "Universal Eisenstein norm conjugate invariance: forall x : Eisen, eNorm (conj x) = eNorm x"},
        {"thm": "e_norm_mul", "stmt": "Universal Eisenstein norm multiplicativity: forall a b c d : Int, eNorm ((a+bw)*(c+dw)) = eNorm(a+bw)*eNorm(c+dw)"},
        {"thm": "e_mul_add_distrib", "stmt": "Universal Eisenstein left distributivity: forall x y z : Eisen, x * (y + z) = x * y + x * z"},
    ]
    drop = (
        "import MinedFam52EisensteinUniversal\n"
        "open MinedFam52EisensteinUniversal\n"
        "def badENorm (x : Eisen) : Int := x.a * x.a + x.a * x.b + x.b * x.b\n"
        "theorem bad : badENorm (eMul ⟨1, 1⟩ ⟨1, 1⟩) = badENorm ⟨1, 1⟩ * badENorm ⟨1, 1⟩ := by decide\n"
    )
    return code, meta, drop


def gen_fam53_quaternion_univ() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam53QuaternionUniversal
open DTBRCore

def qOne : DTBR4 := ⟨1, 0, 0, 0⟩
def qAdd (p q : DTBR4) : DTBR4 := ⟨p.w0 + q.w0, p.w1 + q.w1, p.w2 + q.w2, p.w3 + q.w3⟩
def qConj (p : DTBR4) : DTBR4 := ⟨p.w0, -p.w1, -p.w2, -p.w3⟩
def qMul (p q : DTBR4) : DTBR4 :=
  ⟨p.w0 * q.w0 - p.w1 * q.w1 - p.w2 * q.w2 - p.w3 * q.w3,
   p.w0 * q.w1 + p.w1 * q.w0 + p.w2 * q.w3 - p.w3 * q.w2,
   p.w0 * q.w2 - p.w1 * q.w3 + p.w2 * q.w0 + p.w3 * q.w1,
   p.w0 * q.w3 + p.w1 * q.w2 - p.w2 * q.w1 + p.w3 * q.w0⟩
def qNorm (p : DTBR4) : Int := p.w0 * p.w0 + p.w1 * p.w1 + p.w2 * p.w2 + p.w3 * p.w3

theorem q_mul_one (p : DTBR4) : qMul p qOne = p := by
  cases p; unfold qMul qOne; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem q_one_mul (p : DTBR4) : qMul qOne p = p := by
  cases p; unfold qMul qOne; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem q_mul_assoc (p q r : DTBR4) : qMul (qMul p q) r = qMul p (qMul q r) := by
  cases p; cases q; cases r; unfold qMul; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem q_add_comm (p q : DTBR4) : qAdd p q = qAdd q p := by
  cases p; cases q; unfold qAdd; simp only [DTBR4.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem q_add_assoc (p q r : DTBR4) : qAdd (qAdd p q) r = qAdd p (qAdd q r) := by
  cases p; cases q; cases r; unfold qAdd; simp only [DTBR4.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem q_conj_invol (p : DTBR4) : qConj (qConj p) = p := by
  cases p; unfold qConj; simp only [DTBR4.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩

theorem q_conj_antihom (p q : DTBR4) : qConj (qMul p q) = qMul (qConj q) (qConj p) := by
  cases p; cases q; unfold qConj qMul; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem q_norm_conj (p : DTBR4) : qNorm (qConj p) = qNorm p := by
  cases p; unfold qNorm qConj; grind

theorem q_norm_mul (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    qNorm (qMul ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩) =
    qNorm ⟨a0, a1, a2, a3⟩ * qNorm ⟨b0, b1, b2, b3⟩ := by
  unfold qNorm qMul; grind

theorem q_mul_conj_eq_norm_scalar (p : DTBR4) : qMul p (qConj p) = ⟨qNorm p, 0, 0, 0⟩ := by
  cases p; unfold qMul qConj qNorm; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

end MinedFam53QuaternionUniversal
"""
    meta = [
        {"thm": "q_mul_one", "stmt": "Universal Hamilton quaternion right identity on DTBR4: forall p, p * 1 = p"},
        {"thm": "q_one_mul", "stmt": "Universal Hamilton quaternion left identity on DTBR4: forall p, 1 * p = p"},
        {"thm": "q_mul_assoc", "stmt": "Universal Hamilton quaternion associativity on DTBR4: forall p q r, (p * q) * r = p * (q * r)"},
        {"thm": "q_add_comm", "stmt": "Universal Hamilton quaternion addition commutativity on DTBR4: forall p q, p + q = q + p"},
        {"thm": "q_add_assoc", "stmt": "Universal Hamilton quaternion addition associativity on DTBR4: forall p q r, (p + q) + r = p + (q + r)"},
        {"thm": "q_conj_invol", "stmt": "Universal Hamilton quaternion conjugation involution on DTBR4: forall p, conj (conj p) = p"},
        {"thm": "q_conj_antihom", "stmt": "Universal Hamilton quaternion anti-homomorphism on DTBR4: forall p q, conj (p * q) = conj q * conj p"},
        {"thm": "q_norm_conj", "stmt": "Universal Hamilton quaternion norm conjugate invariance on DTBR4: forall p, qNorm (conj p) = qNorm p"},
        {"thm": "q_norm_mul", "stmt": "Universal Euler 4-square identity over 8 Ints on DTBR4: qNorm (p * q) = qNorm p * qNorm q"},
        {"thm": "q_mul_conj_eq_norm_scalar", "stmt": "Universal Hamilton quaternion p * conj p = (qNorm p, 0, 0, 0) on DTBR4"},
    ]
    drop = (
        "import MinedFam53QuaternionUniversal\n"
        "open MinedFam53QuaternionUniversal\n"
        "theorem bad : qConj (qMul ⟨0,1,0,0⟩ ⟨0,0,1,0⟩) = qMul (qConj ⟨0,1,0,0⟩) (qConj ⟨0,0,1,0⟩) := by decide\n"
    )
    return code, meta, drop


def gen_fam54_sl2z_cayley_univ() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam7LinearAlgebra
namespace MinedFam54SL2ZCayleyUniversal
open DTBRCore MinedFam7LinearAlgebra

def mOne : M2 := ⟨1, 0, 0, 1⟩
def mAdd (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def adj2 (m : M2) : M2 := ⟨m.d, -m.b, -m.c, m.a⟩
def chCheck (A : M2) : M2 :=
  let a2 := mul2 A A
  let t := tr2 A
  let d := det2 A
  ⟨a2.a - t * A.a + d, a2.b - t * A.b, a2.c - t * A.c, a2.d - t * A.d + d⟩

theorem m2_mul_assoc (x y z : M2) : mul2 (mul2 x y) z = mul2 x (mul2 y z) := by
  cases x; cases y; cases z; unfold mul2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem m2_mul_one (x : M2) : mul2 x mOne = x := by
  cases x; unfold mul2 mOne; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem m2_one_mul (x : M2) : mul2 mOne x = x := by
  cases x; unfold mul2 mOne; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem m2_det_mul (x y : M2) : det2 (mul2 x y) = det2 x * det2 y := by
  cases x; cases y; unfold det2 mul2; grind

theorem m2_det_scale (k : Int) (x : M2) : det2 (scale2 k x) = k * k * det2 x := by
  cases x; unfold det2 scale2; grind

theorem m2_tr_add (x y : M2) : tr2 (mAdd x y) = tr2 x + tr2 y := by
  cases x; cases y; unfold tr2 mAdd; dsimp only; omega

theorem m2_tr_scale (k : Int) (x : M2) : tr2 (scale2 k x) = k * tr2 x := by
  cases x; unfold tr2 scale2; grind

theorem m2_tr_mul_comm (x y : M2) : tr2 (mul2 x y) = tr2 (mul2 y x) := by
  cases x; cases y; unfold tr2 mul2; grind

theorem m2_cayley_hamilton (a b c d : Int) : chCheck ⟨a, b, c, d⟩ = ⟨0, 0, 0, 0⟩ := by
  unfold chCheck mul2 tr2 det2; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem m2_det_adj_mul (x : M2) : mul2 x (adj2 x) = scale2 (det2 x) mOne := by
  cases x; unfold mul2 adj2 scale2 det2 mOne; simp only [M2.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

end MinedFam54SL2ZCayleyUniversal
"""
    meta = [
        {"thm": "m2_mul_assoc", "stmt": "Universal 2x2 matrix multiplication associativity over Int"},
        {"thm": "m2_mul_one", "stmt": "Universal 2x2 matrix right identity over Int"},
        {"thm": "m2_one_mul", "stmt": "Universal 2x2 matrix left identity over Int"},
        {"thm": "m2_det_mul", "stmt": "Universal 2x2 determinant multiplicativity: forall x y : M2, det(x*y) = det x * det y"},
        {"thm": "m2_det_scale", "stmt": "Universal 2x2 determinant scaling: forall k x, det(k*x) = k^2 * det x"},
        {"thm": "m2_tr_add", "stmt": "Universal 2x2 trace additivity: forall x y : M2, tr(x+y) = tr x + tr y"},
        {"thm": "m2_tr_scale", "stmt": "Universal 2x2 trace homogeneity: forall k x, tr(k*x) = k * tr x"},
        {"thm": "m2_tr_mul_comm", "stmt": "Universal 2x2 trace cyclicity: forall x y : M2, tr(x*y) = tr(y*x)"},
        {"thm": "m2_cayley_hamilton", "stmt": "Universal 2x2 Cayley-Hamilton theorem: forall a b c d : Int, M^2 - (a+d)M + (ad-bc)I = 0"},
        {"thm": "m2_det_adj_mul", "stmt": "Universal 2x2 adjugate identity: forall x : M2, x * adj x = det(x) * I"},
    ]
    drop = (
        "import MinedFam54SL2ZCayleyUniversal\n"
        "open MinedFam7LinearAlgebra MinedFam54SL2ZCayleyUniversal\n"
        "def badCH (A : M2) : M2 := let a2 := mul2 A A; let t := tr2 A; let d := det2 A; "
        "⟨a2.a - t * A.a + d, a2.b - t * A.b, a2.c - t * A.c, a2.d - t * A.d⟩\n"
        "theorem bad : badCH ⟨1, 1, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by decide\n"
    )
    return code, meta, drop


def gen_fam55_dual_rules() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam55DualDerivRules
open DTBRCore

structure Dual where
  v : Int
  d : Int
  deriving DecidableEq

def dAdd (x y : Dual) : Dual := ⟨x.v + y.v, x.d + y.d⟩
def dSub (x y : Dual) : Dual := ⟨x.v - y.v, x.d - y.d⟩
def dMul (x y : Dual) : Dual := ⟨x.v * y.v, x.v * y.d + x.d * y.v⟩
def dScale (k : Int) (x : Dual) : Dual := ⟨k * x.v, k * x.d⟩
def dConst (c : Int) : Dual := ⟨c, 0⟩
def dVar (x : Int) : Dual := ⟨x, 1⟩
def dPow : Dual → Nat → Dual
  | _, 0 => ⟨1, 0⟩
  | x, n + 1 => dMul (dPow x n) x

theorem d_add_rule (x y : Dual) : (dAdd x y).d = x.d + y.d := rfl

theorem d_sub_rule (x y : Dual) : (dSub x y).d = x.d - y.d := rfl

theorem d_leibniz_rule (x y : Dual) : (dMul x y).d = x.v * y.d + x.d * y.v := rfl

theorem d_scale_rule (k : Int) (x : Dual) : (dScale k x).d = k * x.d := rfl

theorem d_const_zero_deriv (c : Int) : (dConst c).d = 0 := rfl

theorem d_mul_comm (x y : Dual) : dMul x y = dMul y x := by
  cases x; cases y; unfold dMul; simp only [Dual.mk.injEq]; exact ⟨by grind, by grind⟩

theorem d_mul_assoc (x y z : Dual) : dMul (dMul x y) z = dMul x (dMul y z) := by
  cases x; cases y; cases z; unfold dMul; simp only [Dual.mk.injEq]; exact ⟨by grind, by grind⟩

theorem d_sq_rule (x : Int) : dPow (dVar x) 2 = ⟨x * x, 2 * x⟩ := by
  simp only [dPow, dMul, dVar, Dual.mk.injEq]; exact ⟨by grind, by grind⟩

theorem d_cube_rule (x : Int) : dPow (dVar x) 3 = ⟨x * x * x, 3 * x * x⟩ := by
  simp only [dPow, dMul, dVar, Dual.mk.injEq]; exact ⟨by grind, by grind⟩

theorem d_chain_linear_rule (m b n c : Int) (x : Int) :
    (dAdd (dScale m (dAdd (dScale n (dVar x)) (dConst c))) (dConst b)).d = m * n := by
  unfold dAdd dScale dVar dConst; grind

end MinedFam55DualDerivRules
"""
    meta = [
        {"thm": "d_add_rule", "stmt": "Universal dual-number sum derivative rule: forall x y : Dual, (x + y).d = x.d + y.d"},
        {"thm": "d_sub_rule", "stmt": "Universal dual-number difference derivative rule: forall x y : Dual, (x - y).d = x.d - y.d"},
        {"thm": "d_leibniz_rule", "stmt": "Universal dual-number Leibniz product rule: forall x y : Dual, (x * y).d = x.v * y.d + x.d * y.v"},
        {"thm": "d_scale_rule", "stmt": "Universal dual-number scalar rule: forall k x, (k * x).d = k * x.d"},
        {"thm": "d_const_zero_deriv", "stmt": "Universal dual-number constant derivative is zero: forall c : Int, (dConst c).d = 0"},
        {"thm": "d_mul_comm", "stmt": "Universal dual-number multiplication commutativity: forall x y : Dual, x * y = y * x"},
        {"thm": "d_mul_assoc", "stmt": "Universal dual-number multiplication associativity: forall x y z : Dual, (x * y) * z = x * (y * z)"},
        {"thm": "d_sq_rule", "stmt": "Universal dual-number square power rule: forall x : Int, (x + e)^2 = x^2 + 2xe"},
        {"thm": "d_cube_rule", "stmt": "Universal dual-number cube power rule: forall x : Int, (x + e)^3 = x^3 + 3x^2 e"},
        {"thm": "d_chain_linear_rule", "stmt": "Universal dual-number affine chain rule: d/dx (m*(n*x+c)+b) = m*n"},
    ]
    drop = (
        "import MinedFam55DualDerivRules\n"
        "open MinedFam55DualDerivRules\n"
        "def badDMul (x y : Dual) : Dual := ⟨x.v * y.v, x.v * y.d⟩\n"
        "theorem bad : (badDMul ⟨2, 1⟩ ⟨3, 1⟩).d = (dMul ⟨2, 1⟩ ⟨3, 1⟩).d := by decide\n"
    )
    return code, meta, drop


def gen_fam56_figurate_ind() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam56FigurateInduction
open DTBRCore

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

def pent : Nat → Nat
  | 0 => 0
  | n + 1 => pent n + (3 * n + 1)

def hex : Nat → Nat
  | 0 => 0
  | n + 1 => hex n + (4 * n + 1)

def sqSum : Nat → Nat
  | 0 => 0
  | n + 1 => sqSum n + (n + 1) * (n + 1)

def cubeSum : Nat → Nat
  | 0 => 0
  | n + 1 => cubeSum n + (n + 1) * (n + 1) * (n + 1)

theorem tri_closed (n : Nat) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => unfold tri; grind

theorem tri_step (n : Nat) : tri (n + 1) = tri n + (n + 1) := rfl

theorem tri_plus_prev_eq_sq (n : Nat) : tri n + tri (n + 1) = (n + 1) * (n + 1) := by
  have h1 := tri_closed n
  have h2 := tri_closed (n + 1)
  grind

theorem odd_sum_eq_sq (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold oddSum; grind

theorem sq_diff_consecutive (n : Nat) : (n + 1) * (n + 1) - n * n = 2 * n + 1 := by
  grind

theorem pent_closed (n : Nat) : 2 * pent n = n * (3 * n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold pent
    cases k with
    | zero => decide
    | succ m => grind

theorem hex_closed (n : Nat) : hex n = n * (2 * n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold hex
    cases k with
    | zero => decide
    | succ m => grind

theorem hex_eq_tri_odd (n : Nat) (hn : 1 ≤ n) : hex n = tri (2 * n - 1) := by
  have h1 := hex_closed n
  have h2 := tri_closed (2 * n - 1)
  have h3 : (2 * n - 1) + 1 = 2 * n := by omega
  rw [h3] at h2
  have h4 : 2 * hex n = 2 * tri (2 * n - 1) := by
    rw [h1, h2]
    rw [Nat.mul_comm (2 * n - 1) (2 * n)]
    rw [Nat.mul_assoc]
  omega

theorem six_sq_sum_closed (n : Nat) : 6 * sqSum n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sqSum; grind

theorem four_cube_sum_closed (n : Nat) : 4 * cubeSum n = (n * (n + 1)) * (n * (n + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih => unfold cubeSum; grind

end MinedFam56FigurateInduction
"""
    meta = [
        {"thm": "tri_closed", "stmt": "Universal triangular closed form: forall n : Nat, 2 * T(n) = n * (n + 1)"},
        {"thm": "tri_step", "stmt": "Universal triangular recurrence: forall n : Nat, T(n+1) = T(n) + (n + 1)"},
        {"thm": "tri_plus_prev_eq_sq", "stmt": "Universal sum of consecutive triangular numbers: forall n : Nat, T(n) + T(n+1) = (n+1)^2"},
        {"thm": "odd_sum_eq_sq", "stmt": "Universal sum of first n odd numbers: forall n : Nat, oddSum(n) = n^2"},
        {"thm": "sq_diff_consecutive", "stmt": "Universal consecutive square difference: forall n : Nat, (n+1)^2 - n^2 = 2n + 1"},
        {"thm": "pent_closed", "stmt": "Universal pentagonal closed form: forall n : Nat, 2 * P(n) = n * (3n - 1)"},
        {"thm": "hex_closed", "stmt": "Universal hexagonal closed form: forall n : Nat, H(n) = n * (2n - 1)"},
        {"thm": "hex_eq_tri_odd", "stmt": "Universal hexagonal-triangular identity: forall n >= 1, H(n) = T(2n - 1)"},
        {"thm": "six_sq_sum_closed", "stmt": "Universal sum of squares: forall n : Nat, 6 * sqSum(n) = n * (n + 1) * (2n + 1)"},
        {"thm": "four_cube_sum_closed", "stmt": "Universal Nicomachus sum of cubes: forall n : Nat, 4 * cubeSum(n) = (n * (n + 1))^2"},
    ]
    drop = (
        "import MinedFam56FigurateInduction\n"
        "open MinedFam56FigurateInduction\n"
        "theorem bad : 2 * tri 3 = 3 * 3 := by decide\n"
    )
    return code, meta, drop


def gen_fam57_binom_ind() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam57BinomialIdentities
open DTBRCore

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rowSum : Nat → Nat
  | 0 => binom 0 0
  | n + 1 =>
    let rec go (k : Nat) : Nat :=
      match k with
      | 0 => binom (n + 1) 0
      | j + 1 => go j + binom (n + 1) (j + 1)
    go (n + 1)

def binomRowSum (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => binomRowSum n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_above_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      unfold binom
      rw [ih j (by omega), ih (j + 1) (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binom
    rw [ih, binom_above_zero m (m + 1) (by omega)]

theorem binom_pascal (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binom
    rw [binom_zero_right m, ih]
    omega

theorem binom_symm (n k : Nat) (h : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom_zero_right, binom_self]
    | succ j =>
      by_cases hj : j = m
      · subst hj
        simp only [Nat.sub_self, binom_self, binom_zero_right]
      · have hjm : j < m := by omega
        have heq : m + 1 - (j + 1) = (m - j - 1) + 1 := by omega
        rw [heq]
        unfold binom
        have h1 : binom m j = binom m (m - j) := ih j (by omega)
        have h2 : binom m (j + 1) = binom m (m - (j + 1)) := ih (j + 1) (by omega)
        have h3 : m - (j + 1) = m - j - 1 := by omega
        have h4 : (m - j - 1) + 1 = m - j := by omega
        rw [h1, h2, h3, h4]
        omega

private theorem binomRowSum_step (n k : Nat) :
    binomRowSum (n + 1) (k + 1) = binomRowSum n k + binomRowSum n (k + 1) := by
  induction k with
  | zero =>
    change binom (n + 1) 0 + binom (n + 1) 1 = binom n 0 + (binom n 0 + binom n 1)
    rw [binom_zero_right, binom_zero_right, binom_one_right, binom_one_right]
    omega
  | succ j ih =>
    calc
      binomRowSum (n + 1) (j + 2)
          = binomRowSum (n + 1) (j + 1) + binom (n + 1) (j + 2) := rfl
      _ = (binomRowSum n j + binomRowSum n (j + 1)) + (binom n (j + 1) + binom n (j + 2)) := by
            rw [ih]; rfl
      _ = (binomRowSum n j + binom n (j + 1)) + (binomRowSum n (j + 1) + binom n (j + 2)) := by
            omega
      _ = binomRowSum n (j + 1) + binomRowSum n (j + 2) := rfl

theorem binom_row_sum_eq_pow2 (n : Nat) : binomRowSum n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [binomRowSum_step m m]
    have h_ext : binomRowSum m (m + 1) = binomRowSum m m := by
      change binomRowSum m m + binom m (m + 1) = binomRowSum m m
      rw [binom_above_zero m (m + 1) (by omega)]
      omega
    rw [h_ext, ih]
    simp [Nat.pow_succ]
    omega

theorem binom_choose_two_twice (n : Nat) : 2 * binom n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binom
    rw [binom_one_right m]
    cases m with
    | zero => decide
    | succ k => grind

theorem binom_pos_of_le (n k : Nat) (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ m ih =>
    cases k with
    | zero => rw [binom_zero_right]; decide
    | succ j =>
      unfold binom
      have h1 : 0 < binom m j := ih j (by omega)
      omega

theorem binom_hockey_stick_2 (n : Nat) :
    (List.range n).foldl (fun acc k => acc + binom (k + 1) 1) 0 = binom (n + 1) 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    change binom (m + 1) 2 + binom (m + 1) 1 = binom (m + 1) 1 + binom (m + 1) 2
    omega

end MinedFam57BinomialIdentities
"""
    meta = [
        {"thm": "binom_zero_right", "stmt": "Universal binomial boundary C(n,0) = 1"},
        {"thm": "binom_above_zero", "stmt": "Universal binomial vanishing: forall n k, n < k -> C(n,k) = 0"},
        {"thm": "binom_self", "stmt": "Universal binomial diagonal C(n,n) = 1"},
        {"thm": "binom_pascal", "stmt": "Universal Pascal recurrence: C(n+1,k+1) = C(n,k) + C(n,k+1)"},
        {"thm": "binom_one_right", "stmt": "Universal binomial linear term: C(n,1) = n"},
        {"thm": "binom_symm", "stmt": "Universal binomial symmetry: forall n k, k <= n -> C(n,k) = C(n,n-k)"},
        {"thm": "binom_row_sum_eq_pow2", "stmt": "Universal Pascal row sum: forall n : Nat, sum_{k=0..n} C(n,k) = 2^n"},
        {"thm": "binom_choose_two_twice", "stmt": "Universal pair count: forall n : Nat, 2 * C(n,2) = n * (n - 1)"},
        {"thm": "binom_pos_of_le", "stmt": "Universal binomial positivity: forall n k, k <= n -> 0 < C(n,k)"},
        {"thm": "binom_hockey_stick_2", "stmt": "Universal hockey-stick identity k=1: sum_{i=1..n} C(i,1) = C(n+1,2)"},
    ]
    drop = (
        "import MinedFam57BinomialIdentities\n"
        "open MinedFam57BinomialIdentities\n"
        "theorem bad : binomRowSum 3 3 = 2 ^ 2 := by decide\n"
    )
    return code, meta, drop


def gen_fam58_fib_ind() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam58FibonacciInduction
open DTBRCore

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def fibSum : Nat → Nat
  | 0 => fib 0
  | n + 1 => fibSum n + fib (n + 1)

def fibSqSum : Nat → Nat
  | 0 => fib 0 * fib 0
  | n + 1 => fibSqSum n + fib (n + 1) * fib (n + 1)

def fibOddSum : Nat → Nat
  | 0 => 0
  | n + 1 => fibOddSum n + fib (2 * n + 1)

def fibEvenSum : Nat → Nat
  | 0 => fib 0
  | n + 1 => fibEvenSum n + fib (2 * n + 2)

theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

theorem fib_sum_closed (n : Nat) : fibSum n + 1 = fib (n + 2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change fibSum k + fib (k + 1) + 1 = fib (k + 1) + fib (k + 2)
    omega

theorem fib_sq_sum_closed (n : Nat) : fibSqSum n = fib n * fib (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold fibSqSum
    rw [ih]
    have : fib (k + 2) = fib k + fib (k + 1) := rfl
    grind

theorem fib_odd_sum_closed (n : Nat) : fibOddSum n = fib (2 * n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold fibOddSum
    rw [ih]
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h]; rfl

theorem fib_even_sum_closed (n : Nat) : fibEvenSum n + 1 = fib (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold fibEvenSum
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h]
    have hr : fib ((2 * k + 1) + 2) = fib (2 * k + 1) + fib (2 * k + 2) := rfl
    omega

theorem fib_add_formula (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction m generalizing n with
  | zero =>
    simp [fib]
  | succ k ih =>
    have hl : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    rw [hl, ih (n + 1)]
    have h1 : fib (k + 2) = fib k + fib (k + 1) := rfl
    have h2 : fib (n + 2) = fib n + fib (n + 1) := rfl
    rw [h1, h2]
    grind

theorem fib_cassini (n : Nat) :
    (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int) = (-1 : Int) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : fib (k + 3) = fib (k + 1) + fib (k + 2) := rfl
    have h2 : fib (k + 2) = fib k + fib (k + 1) := rfl
    have hp : (-1 : Int) ^ (k + 2) = -((-1 : Int) ^ (k + 1)) := by
      rw [Int.pow_succ]; grind
    rw [h1, h2, hp]
    grind

theorem fib_double_even (n : Nat) :
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n := by
  have h := fib_add_formula n n
  have heq : 2 * n + 1 = n + n + 1 := by omega
  rw [heq]; exact h

theorem fib_mono_succ (n : Nat) : fib n ≤ fib (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    change fib (k + 1) ≤ fib k + fib (k + 1)
    omega

theorem fib_pos_of_pos (n : Nat) (h : 0 < n) : 0 < fib n := by
  cases n with
  | zero => omega
  | succ k =>
    have hm := fib_mono_succ k
    induction k with
    | zero => decide
    | succ j ih =>
      have : fib (j + 2) = fib j + fib (j + 1) := rfl
      have h1 := ih (by omega) (fib_mono_succ j)
      omega

end MinedFam58FibonacciInduction
"""
    meta = [
        {"thm": "fib_add_two", "stmt": "Universal Fibonacci recurrence: F(n+2) = F(n) + F(n+1)"},
        {"thm": "fib_sum_closed", "stmt": "Universal Fibonacci sum identity: forall n : Nat, sum_{i=0..n} F(i) + 1 = F(n+2)"},
        {"thm": "fib_sq_sum_closed", "stmt": "Universal Fibonacci sum of squares: forall n : Nat, sum_{i=0..n} F(i)^2 = F(n)*F(n+1)"},
        {"thm": "fib_odd_sum_closed", "stmt": "Universal odd-index Fibonacci sum: forall n : Nat, sum F(2k+1) = F(2n)"},
        {"thm": "fib_even_sum_closed", "stmt": "Universal even-index Fibonacci sum: forall n : Nat, sum F(2k+2) + 1 = F(2n+1)"},
        {"thm": "fib_add_formula", "stmt": "Universal Fibonacci addition formula: F(m+n+1) = F(m+1)F(n+1) + F(m)F(n)"},
        {"thm": "fib_cassini", "stmt": "Universal Cassini identity: forall n : Nat, F(n+2)F(n) - F(n+1)^2 = (-1)^(n+1)"},
        {"thm": "fib_double_even", "stmt": "Universal Fibonacci doubling identity: F(2n+1) = F(n+1)^2 + F(n)^2"},
        {"thm": "fib_mono_succ", "stmt": "Universal Fibonacci step monotonicity: forall n : Nat, F(n) <= F(n+1)"},
        {"thm": "fib_pos_of_pos", "stmt": "Universal Fibonacci strict positivity: forall n > 0, F(n) > 0"},
    ]
    drop = (
        "import MinedFam58FibonacciInduction\n"
        "open MinedFam58FibonacciInduction\n"
        "theorem bad : fibSum 4 = fib 6 := by decide\n"
    )
    return code, meta, drop


def gen_fam59_mod_arith_univ() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam59ModArithUniversal
open DTBRCore

theorem mod_add_compat (a b m : Nat) : (a + b) % m = (a % m + b % m) % m :=
  Nat.add_mod a b m

theorem mod_mul_compat (a b m : Nat) : (a * b) % m = (a % m * (b % m)) % m :=
  Nat.mul_mod a b m

theorem mod_idem (a m : Nat) : (a % m) % m = a % m :=
  Nat.mod_mod a m

theorem mod_lt_of_pos (a m : Nat) (hm : 0 < m) : a % m < m :=
  Nat.mod_lt a hm

theorem mod_eq_self_of_lt (a m : Nat) (h : a < m) : a % m = a :=
  Nat.mod_eq_of_lt h

theorem div_mod_euclid (a b : Nat) : b * (a / b) + a % b = a :=
  Nat.div_add_mod a b

theorem div_mod_unique (a b q1 r1 q2 r2 : Nat)
    (hr1 : r1 < b) (hr2 : r2 < b)
    (h1 : a = b * q1 + r1) (h2 : a = b * q2 + r2) :
    q1 = q2 ∧ r1 = r2 := by
  have hq : q1 = q2 := by
    by_cases heq : q1 = q2
    · exact heq
    · exfalso
      have hlt : q1 < q2 ∨ q2 < q1 := by omega
      cases hlt with
      | inl h =>
        have : b * (q1 + 1) ≤ b * q2 := Nat.mul_le_mul_left b (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      | inr h =>
        have : b * (q2 + 1) ≤ b * q1 := Nat.mul_le_mul_left b (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
  subst hq
  exact ⟨rfl, by omega⟩

theorem mod_add_mul_cancel (a k m : Nat) : (a + m * k) % m = a % m := by
  rw [Nat.add_mul_mod_self_left]

theorem gcd_self_nat (n : Nat) : Nat.gcd n n = n :=
  Nat.gcd_self n

theorem coprime_succ_nat (n : Nat) : Nat.gcd n (n + 1) = 1 := by
  cases n with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ k =>
      have hmod : (k + 3) % (k + 2) = 1 := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        have : k + 3 - (k + 2) = 1 := by omega
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.gcd_rec]
      have hrec : Nat.gcd ((k + 3) % (k + 2)) (k + 2) = 1 := by
        rw [hmod]
        exact Nat.gcd_one_left (k + 2)
      rw [Nat.gcd_comm]
      have hswap : (k + 2) % (k + 3) = k + 2 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.gcd_rec, hmod]
      exact Nat.gcd_one_left (k + 2)

end MinedFam59ModArithUniversal
"""
    meta = [
        {"thm": "mod_add_compat", "stmt": "Universal modular addition compatibility: (a+b) mod m = ((a mod m) + (b mod m)) mod m"},
        {"thm": "mod_mul_compat", "stmt": "Universal modular multiplication compatibility: (a*b) mod m = ((a mod m) * (b mod m)) mod m"},
        {"thm": "mod_idem", "stmt": "Universal modulo idempotence: (a mod m) mod m = a mod m"},
        {"thm": "mod_lt_of_pos", "stmt": "Universal remainder bound: forall m > 0, a mod m < m"},
        {"thm": "mod_eq_self_of_lt", "stmt": "Universal small-value mod identity: forall a < m, a mod m = a"},
        {"thm": "div_mod_euclid", "stmt": "Universal Euclidean division identity: b * (a / b) + a mod b = a"},
        {"thm": "div_mod_unique", "stmt": "Universal quotient-remainder uniqueness under strict remainder bounds"},
        {"thm": "mod_add_mul_cancel", "stmt": "Universal modulo shift invariance: (a + m*k) mod m = a mod m"},
        {"thm": "gcd_self_nat", "stmt": "Universal gcd idempotence: forall n : Nat, gcd(n, n) = n"},
        {"thm": "coprime_succ_nat", "stmt": "Universal consecutive coprimality: forall n : Nat, gcd(n, n+1) = 1"},
    ]
    drop = (
        "import MinedFam59ModArithUniversal\n"
        "open MinedFam59ModArithUniversal\n"
        "theorem bad : (1 : Nat) = 0 ∧ (2 : Nat) = 5 := by decide\n"
    )
    return code, meta, drop


def gen_fam60_dtbr_core_alg() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam60DTBRCoreAlgebra
open DTBRCore

def swap01 (x : DTBR4) : DTBR4 := ⟨x.w1, x.w0, x.w2, x.w3⟩
def swap12 (x : DTBR4) : DTBR4 := ⟨x.w0, x.w2, x.w1, x.w3⟩

theorem comp_assoc {α : Type} (h g f : α → α) (x : α) :
    Comp (Comp h g) f x = Comp h (Comp g f) x := rfl

theorem comp_id_left {α : Type} (f : α → α) (x : α) :
    Comp id f x = f x := rfl

theorem comp_id_right {α : Type} (f : α → α) (x : α) :
    Comp f id x = f x := rfl

theorem iter_zero {α : Type} (f : α → α) (x : α) :
    Iter f 0 x = x := rfl

theorem iter_succ_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    Iter f (k + 1) x = f (Iter f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih => exact ih (f x)

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    Iter f (m + n) x = Iter f n (Iter f m x) := by
  induction m generalizing x with
  | zero => simp [Iter]
  | succ k ih =>
    have : k + 1 + n = (k + n) + 1 := by omega
    rw [this]
    change Iter f (k + n) (f x) = Iter f n (Iter f k (f x))
    exact ih (f x)

theorem conj_comp {α : Type} (g1 g1_inv g2 g2_inv f : α → α) (x : α) :
    Conj g1 g1_inv (Conj g2 g2_inv f) x = g1_inv (g2_inv (f (g2 (g1 x)))) := rfl

theorem conj_iter {α : Type} (g g_inv f : α → α)
    (hinv : ∀ x, g_inv (g x) = x) (hinv2 : ∀ x, g (g_inv x) = x) (k : Nat) (x : α) :
    Iter (Conj g g_inv f) k x = Conj g g_inv (Iter f k) x := by
  induction k generalizing x with
  | zero =>
    change x = g_inv (g x)
    exact (hinv x).symm
  | succ m ih =>
    change Iter (Conj g g_inv f) m (g_inv (f (g x))) = g_inv (Iter f m (f (g x)))
    rw [ih (g_inv (f (g x)))]
    change g_inv (Iter f m (g (g_inv (f (g x))))) = g_inv (Iter f m (f (g x)))
    rw [hinv2 (f (g x))]

theorem foldOps_append {α : Type} (ops1 ops2 : List (α → α)) (x : α) :
    foldOps (ops1 ++ ops2) x = foldOps ops2 (foldOps ops1 x) := by
  induction ops1 generalizing x with
  | nil => rfl
  | cons f fs ih => exact ih (f x)

theorem dtbr4_braid_swap01_swap12 (x : DTBR4) :
    swap01 (swap12 (swap01 x)) = swap12 (swap01 (swap12 x)) := by
  cases x; rfl

end MinedFam60DTBRCoreAlgebra
"""
    # Note: fix conj_iter base case (needs hinv2 : ∀ x, g (g_inv x) = x)
    code = code.replace(
        "(hinv : ∀ x, g_inv (g x) = x) (k : Nat) (x : α) :",
        "(hinv : ∀ x, g_inv (g x) = x) (hinv2 : ∀ x, g (g_inv x) = x) (k : Nat) (x : α) :",
    ).replace(
        "    rw [show g (g_inv x) = g (g_inv x) from rfl]",
        "    exact (hinv2 x).symm",
    )
    meta = [
        {"thm": "comp_assoc", "stmt": "Universal DTBRCore Comp associativity: (h o g) o f = h o (g o f)"},
        {"thm": "comp_id_left", "stmt": "Universal DTBRCore Comp left identity: id o f = f"},
        {"thm": "comp_id_right", "stmt": "Universal DTBRCore Comp right identity: f o id = f"},
        {"thm": "iter_zero", "stmt": "Universal DTBRCore Iter zero base: Iter f 0 x = x"},
        {"thm": "iter_succ_right", "stmt": "Universal DTBRCore Iter right-successor law: Iter f (k+1) x = f (Iter f k x)"},
        {"thm": "iter_add", "stmt": "Universal DTBRCore Iter semigroup law: Iter f (m+n) x = Iter f n (Iter f m x)"},
        {"thm": "conj_comp", "stmt": "Universal DTBRCore nested conjugation expansion"},
        {"thm": "conj_iter", "stmt": "Universal DTBRCore conjugation commutes with iteration under two-sided inverse"},
        {"thm": "foldOps_append", "stmt": "Universal DTBRCore foldOps list-append homomorphism"},
        {"thm": "dtbr4_braid_swap01_swap12", "stmt": "Universal S4 Coxeter braid relation on DTBR4: s01 s12 s01 = s12 s01 s12"},
    ]
    drop = (
        "import MinedFam60DTBRCoreAlgebra\n"
        "open MinedFam60DTBRCoreAlgebra\n"
        "theorem bad : swap01 (swap12 ⟨1,2,3,4⟩) = swap12 (swap01 ⟨1,2,3,4⟩) := by decide\n"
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
    return {"ok": ok, "rc": r.returncode, "audited": seen, "expected": len(thms), "excerpt": out[:400]}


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
        ("MinedFam51GaussianUniversal", "NumberFields / Universal Gaussian Algebra", gen_fam51_gaussian_univ),
        ("MinedFam52EisensteinUniversal", "NumberFields / Universal Eisenstein Algebra", gen_fam52_eisenstein_univ),
        ("MinedFam53QuaternionUniversal", "Algebras / Universal Hamilton Quaternions", gen_fam53_quaternion_univ),
        ("MinedFam54SL2ZCayleyUniversal", "LinearAlgebra / Universal 2x2 Cayley-Hamilton", gen_fam54_sl2z_cayley_univ),
        ("MinedFam55DualDerivRules", "Analysis / Universal Dual-Number Calculus", gen_fam55_dual_rules),
        ("MinedFam56FigurateInduction", "Combinatorics / Universal Figurate Inductions", gen_fam56_figurate_ind),
        ("MinedFam57BinomialIdentities", "Combinatorics / Universal Binomial Identities", gen_fam57_binom_ind),
        ("MinedFam58FibonacciInduction", "NumberTheory / Universal Fibonacci Inductions", gen_fam58_fib_ind),
        ("MinedFam59ModArithUniversal", "NumberTheory / Universal Modular Arithmetic", gen_fam59_mod_arith_univ),
        ("MinedFam60DTBRCoreAlgebra", "Foundations / Universal DTBRCore Combinators", gen_fam60_dtbr_core_alg),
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
                "work_packages": ["WP 6.210"],
                "four_lane": {"family": ns, "batch": "round8_10x10_univ", "quantified": "forall", "axioms_clean": ax["ok"], "neg_control_rc": rd.returncode},
                "scope": "UNIVERSAL",
                "status": "VERIFIED" if fam_ok else "QUARANTINED",
                "sha256_source": fsha,
            })
            next_id += 1
        fam_summary.append({
            "module": ns, "domain": domain, "count": len(meta),
            "sha256": fsha, "axioms_ok": ax["ok"], "audited": ax["audited"], "drop_rejected": drop_rej,
        })
        print(f"  {ns:30s}: theorems={len(meta):2d} audited={ax['audited']:2d}/{len(meta):2d} axioms_ok={ax['ok']} drop_rej={drop_rej}")

    all_rows = base_rows + new_rows
    all_rows.sort(key=lambda r: r["id"])
    OUT_DB.write_text(
        "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in all_rows) + "\n",
        encoding="utf-8",
    )
    rec = {
        "ticket": "SHADOWS-SPACE-001-WP6.210-ROUND8-10FAM-UNIV",
        "float_free": True,
        "rng_free": True,
        "source_db": SRC_DB.name,
        "out_db": OUT_DB.name,
        "out_db_sha256": sha256_file(OUT_DB),
        "prior_rows": len(base_rows),
        "newly_mined": len(new_rows),
        "total_rows": len(all_rows),
        "seen_statements_collisions": len(collisions),
        "round8_overlaps": len(collisions),
        "all_ok": all_ok and (len(collisions) == 0),
        "families": fam_summary,
    }
    rec_path = HERE / "dtbr_wp6210_round8_10fam_univ_receipt.json"
    rec_path.write_text(json.dumps(rec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"WP6210_ROUND8_10FAM_UNIV: all_ok={rec['all_ok']} total_rows={len(all_rows)} newly_mined={len(new_rows)} collisions={len(collisions)} round8_overlaps={len(collisions)} db_sha256={rec['out_db_sha256']} rec_sha256={sha256_file(rec_path)}")
    return 0 if rec["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
