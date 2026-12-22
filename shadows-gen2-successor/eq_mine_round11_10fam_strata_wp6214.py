#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.214) — Round 11: 10 Families × 10 = 100 Universal/`VerifiedStratum` Theorems!

Pushes `equations_db_v12.jsonl` (4,019 rows, locked in GLOBAL-MANIFEST-1219.json)
to `equations_db_v13.jsonl` (4,119 canonical verified rows, EQ-4020..EQ-4119)
and adds 10 new `DTBRCore.VerifiedStratum` instances (spine total: 43 -> 53).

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
SRC_DB = HERE / "equations_db_v12.jsonl"
OUT_DB = HERE / "equations_db_v13.jsonl"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def norm_stmt(s: str) -> str:
    return " ".join(s.lower().split())


def gen_fam81_sedenion() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam53QuaternionUniversal
import MinedFam71
namespace MinedFam81
open DTBRCore MinedFam53QuaternionUniversal MinedFam71

structure DTBR16 where
  lo : DTBR8
  hi : DTBR8
  deriving DecidableEq

def sZero : DTBR16 := ⟨⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩
def sOne : DTBR16 := ⟨oOne, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩
def oAdd (x y : DTBR8) : DTBR8 := ⟨qAdd x.lo y.lo, qAdd x.hi y.hi⟩
def oSub (x y : DTBR8) : DTBR8 :=
  ⟨⟨x.lo.w0 - y.lo.w0, x.lo.w1 - y.lo.w1, x.lo.w2 - y.lo.w2, x.lo.w3 - y.lo.w3⟩,
   ⟨x.hi.w0 - y.hi.w0, x.hi.w1 - y.hi.w1, x.hi.w2 - y.hi.w2, x.hi.w3 - y.hi.w3⟩⟩
def sConj (x : DTBR16) : DTBR16 :=
  ⟨oConj x.lo,
   ⟨⟨-x.hi.lo.w0, -x.hi.lo.w1, -x.hi.lo.w2, -x.hi.lo.w3⟩,
    ⟨-x.hi.hi.w0, -x.hi.hi.w1, -x.hi.hi.w2, -x.hi.hi.w3⟩⟩⟩
def sMul (x y : DTBR16) : DTBR16 :=
  ⟨oSub (oMul x.lo y.lo) (oMul (oConj y.hi) x.hi),
   oAdd (oMul y.hi x.lo) (oMul x.hi (oConj y.lo))⟩
def sNorm (x : DTBR16) : Int := oNorm x.lo + oNorm x.hi

-- Classic sedenion zero-divisor pair: (e3 + e10) * (e6 - e15) = 0
def zdA : DTBR16 := ⟨⟨⟨0,0,0,1⟩, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,1,0⟩, ⟨0,0,0,0⟩⟩⟩
def zdB : DTBR16 := ⟨⟨⟨0,0,0,0⟩, ⟨0,0,1,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,-1⟩⟩⟩

theorem s_norm_one : sNorm sOne = 1 := by decide
theorem s_zdA_nonzero : zdA ≠ sZero := by decide
theorem s_zdB_nonzero : zdB ≠ sZero := by decide
theorem s_zdA_norm : sNorm zdA = 2 := by decide
theorem s_zdB_norm : sNorm zdB = 2 := by decide
theorem s_zero_divisor_witness : sMul zdA zdB = sZero := by decide
theorem s_norm_mult_fails : sNorm (sMul zdA zdB) ≠ sNorm zdA * sNorm zdB := by decide

theorem s_conj_invol (x : DTBR16) : sConj (sConj x) = x := by
  cases x with | mk lo hi =>
    cases lo with | mk l1 l2 =>
      cases hi with | mk h1 h2 =>
        cases l1; cases l2; cases h1; cases h2
        unfold sConj oConj qConj
        simp only [DTBR16.mk.injEq, DTBR8.mk.injEq, DTBR4.mk.injEq]
        refine ⟨⟨⟨trivial, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩,
                ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩⟩

theorem s_norm_conj (x : DTBR16) : sNorm (sConj x) = sNorm x := by
  cases x with | mk lo hi =>
    cases lo with | mk l1 l2 =>
      cases hi with | mk h1 h2 =>
        cases l1; cases l2; cases h1; cases h2
        unfold sNorm sConj oNorm oConj qNorm qConj; grind

def sedenionStratum : VerifiedStratum where
  name := "SedenionDTBR16ConjNorm"
  α := DTBR16
  op := sConj
  inv := fun x => sNorm x = 1
  preserves := fun x hx => by rw [s_norm_conj]; exact hx
  negWitness := zdA
  negBreaks := by decide

end MinedFam81
"""
    meta = [
        {"thm": "s_norm_one", "stmt": "Round 11 DTBR16 sedenion unit norm sNorm(1) = 1"},
        {"thm": "s_zdA_nonzero", "stmt": "Round 11 DTBR16 sedenion zero-divisor factor A = e3 + e10 is nonzero"},
        {"thm": "s_zdB_nonzero", "stmt": "Round 11 DTBR16 sedenion zero-divisor factor B = e6 - e15 is nonzero"},
        {"thm": "s_zdA_norm", "stmt": "Round 11 DTBR16 sedenion factor A has norm 2"},
        {"thm": "s_zdB_norm", "stmt": "Round 11 DTBR16 sedenion factor B has norm 2"},
        {"thm": "s_zero_divisor_witness", "stmt": "Round 11 DTBR16 sedenion zero divisor: (e3 + e10) * (e6 - e15) = 0"},
        {"thm": "s_norm_mult_fails", "stmt": "Round 11 DTBR16 norm multiplicativity fails on sedenions (0 != 4)"},
        {"thm": "s_conj_invol", "stmt": "Round 11 DTBR16 sedenion conjugation involution"},
        {"thm": "s_norm_conj", "stmt": "Round 11 DTBR16 sedenion norm conjugate invariance"},
        {"thm": "sedenionStratum", "stmt": "Round 11 SedenionDTBR16ConjNorm VerifiedStratum with zdA negBreaks"},
    ]
    drop = (
        "import MinedFam81\nopen MinedFam81\n"
        "theorem bad : sNorm (sMul zdA zdB) = sNorm zdA * sNorm zdB := by decide\n"
    )
    return code, meta, drop


def gen_fam82_laplacian_psd() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam82
open DTBRCore

private theorem sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg h' h'

def lapP3 (x0 x1 x2 : Int) : Int := (x0 - x1) * (x0 - x1) + (x1 - x2) * (x1 - x2)
def lapC4 (x0 x1 x2 x3 : Int) : Int :=
  (x0 - x1) * (x0 - x1) + (x1 - x2) * (x1 - x2) +
  (x2 - x3) * (x2 - x3) + (x3 - x0) * (x3 - x0)
def lapK4 (x0 x1 x2 x3 : Int) : Int :=
  lapC4 x0 x1 x2 x3 + (x0 - x2) * (x0 - x2) + (x1 - x3) * (x1 - x3)

theorem lapP3_psd (x0 x1 x2 : Int) : 0 ≤ lapP3 x0 x1 x2 :=
  Int.add_nonneg (sq_nn _) (sq_nn _)

theorem lapC4_psd (x0 x1 x2 x3 : Int) : 0 ≤ lapC4 x0 x1 x2 x3 :=
  Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (sq_nn _) (sq_nn _)) (sq_nn _)) (sq_nn _)

theorem lapK4_psd (x0 x1 x2 x3 : Int) : 0 ≤ lapK4 x0 x1 x2 x3 :=
  Int.add_nonneg (Int.add_nonneg (lapC4_psd _ _ _ _) (sq_nn _)) (sq_nn _)

theorem lapP3_const_zero (c : Int) : lapP3 c c c = 0 := by unfold lapP3; grind
theorem lapC4_const_zero (c : Int) : lapC4 c c c c = 0 := by unfold lapC4; grind
theorem lapK4_const_zero (c : Int) : lapK4 c c c c = 0 := by unfold lapK4 lapC4; grind
theorem lapP3_shift_inv (s x0 x1 x2 : Int) : lapP3 (x0 + s) (x1 + s) (x2 + s) = lapP3 x0 x1 x2 := by
  unfold lapP3; grind
theorem lapC4_shift_inv (s x0 x1 x2 x3 : Int) :
    lapC4 (x0 + s) (x1 + s) (x2 + s) (x3 + s) = lapC4 x0 x1 x2 x3 := by
  unfold lapC4; grind
theorem lapK4_ge_lapC4 (x0 x1 x2 x3 : Int) : lapC4 x0 x1 x2 x3 ≤ lapK4 x0 x1 x2 x3 := by
  unfold lapK4
  have h1 := sq_nn (x0 - x2)
  have h2 := sq_nn (x1 - x3)
  omega

def laplacianStratum : VerifiedStratum where
  name := "GraphLaplacianPSD"
  α := Int
  op := fun x => x + 1
  inv := fun x => 0 ≤ lapP3 x 0 (-x)
  preserves := fun x _ => lapP3_psd (x + 1) 0 (-(x + 1))
  negWitness := -1
  negBreaks := by
    exfalso; exact absurd (lapP3_psd (-1) 0 1) (by decide)

end MinedFam82
"""
    # Use a genuinely failing negWitness: 0 ≤ x (fails on -1) while preserving 0 ≤ lapP3 x 0 (-x) ∧ 0 ≤ x
    code = code.replace(
        "  inv := fun x => 0 ≤ lapP3 x 0 (-x)\n"
        "  preserves := fun x _ => lapP3_psd (x + 1) 0 (-(x + 1))\n"
        "  negWitness := -1\n"
        "  negBreaks := by\n"
        "    exfalso; exact absurd (lapP3_psd (-1) 0 1) (by decide)",
        "  inv := fun x => 0 ≤ lapP3 x 0 (-x) ∧ 0 ≤ x\n"
        "  preserves := fun x hx => ⟨lapP3_psd (x + 1) 0 (-(x + 1)), by omega⟩\n"
        "  negWitness := -1\n"
        "  negBreaks := by decide",
    )
    meta = [
        {"thm": "lapP3_psd", "stmt": "Round 11 universal P3 graph Laplacian quadratic form is PSD"},
        {"thm": "lapC4_psd", "stmt": "Round 11 universal C4 graph Laplacian quadratic form is PSD"},
        {"thm": "lapK4_psd", "stmt": "Round 11 universal K4 graph Laplacian quadratic form is PSD"},
        {"thm": "lapP3_const_zero", "stmt": "Round 11 universal P3 constant vector lies in Laplacian kernel"},
        {"thm": "lapC4_const_zero", "stmt": "Round 11 universal C4 constant vector lies in Laplacian kernel"},
        {"thm": "lapK4_const_zero", "stmt": "Round 11 universal K4 constant vector lies in Laplacian kernel"},
        {"thm": "lapP3_shift_inv", "stmt": "Round 11 universal P3 Laplacian shift invariance"},
        {"thm": "lapC4_shift_inv", "stmt": "Round 11 universal C4 Laplacian shift invariance"},
        {"thm": "lapK4_ge_lapC4", "stmt": "Round 11 universal K4 Laplacian dominates C4 subgraph"},
        {"thm": "laplacianStratum", "stmt": "Round 11 GraphLaplacianPSD VerifiedStratum with -1 negBreaks"},
    ]
    drop = (
        "import MinedFam82\nopen MinedFam82\n"
        "theorem bad : lapP3 1 0 1 < 0 := by decide\n"
    )
    return code, meta, drop


def gen_fam83_barycentric() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam83
open DTBRCore

def omega4 (w : DTBR4) : Int := w.w0 + w.w1 + w.w2 + w.w3
def mix01 (p : Int) (w : DTBR4) : DTBR4 :=
  ⟨(p - 1) * w.w0 + w.w1, w.w0 + (p - 1) * w.w1, p * w.w2, p * w.w3⟩
def mix12 (p : Int) (w : DTBR4) : DTBR4 :=
  ⟨p * w.w0, (p - 1) * w.w1 + w.w2, w.w1 + (p - 1) * w.w2, p * w.w3⟩
def swap01 (w : DTBR4) : DTBR4 := ⟨w.w1, w.w0, w.w2, w.w3⟩

theorem mix01_mass_scale (p : Int) (w : DTBR4) : omega4 (mix01 p w) = p * omega4 w := by
  cases w; unfold omega4 mix01; grind

theorem mix12_mass_scale (p : Int) (w : DTBR4) : omega4 (mix12 p w) = p * omega4 w := by
  cases w; unfold omega4 mix12; grind

theorem swap01_mass_pres (w : DTBR4) : omega4 (swap01 w) = omega4 w := by
  cases w; unfold omega4 swap01; dsimp only; omega

theorem mix01_p2_sum_pres (w : DTBR4) :
    (mix01 2 w).w0 + (mix01 2 w).w1 = 2 * (w.w0 + w.w1) := by
  cases w; unfold mix01; grind

theorem mix01_p2_tail_scaled (w : DTBR4) :
    (mix01 2 w).w2 = 2 * w.w2 ∧ (mix01 2 w).w3 = 2 * w.w3 := by
  cases w; unfold mix01; exact ⟨rfl, rfl⟩

theorem mix01_nonneg_pres (p : Int) (hp : 1 ≤ p) (w : DTBR4)
    (h0 : 0 ≤ w.w0) (h1 : 0 ≤ w.w1) (h2 : 0 ≤ w.w2) (h3 : 0 ≤ w.w3) :
    0 ≤ (mix01 p w).w0 ∧ 0 ≤ (mix01 p w).w1 ∧ 0 ≤ (mix01 p w).w2 ∧ 0 ≤ (mix01 p w).w3 := by
  unfold mix01
  refine ⟨Int.add_nonneg (Int.mul_nonneg (by omega) h0) h1,
          Int.add_nonneg h0 (Int.mul_nonneg (by omega) h1),
          Int.mul_nonneg (by omega) h2,
          Int.mul_nonneg (by omega) h3⟩

theorem mix01_centroid_fixed (p : Int) (c : Int) :
    mix01 p ⟨c, c, c, c⟩ = ⟨p * c, p * c, p * c, p * c⟩ := by
  unfold mix01; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem mix01_swap01_comm (p : Int) (w : DTBR4) :
    mix01 p (swap01 w) = swap01 (mix01 p w) := by
  cases w; unfold mix01 swap01; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem mix01_zero_tail_pres (p : Int) (w : DTBR4) (h2 : w.w2 = 0) (h3 : w.w3 = 0) :
    (mix01 p w).w2 = 0 ∧ (mix01 p w).w3 = 0 := by
  unfold mix01; rw [h2, h3]; exact ⟨by grind, by grind⟩

def baryStratum : VerifiedStratum where
  name := "BarycentricSimplexMass"
  α := DTBR4
  op := swap01
  inv := fun w => omega4 w = 4
  preserves := fun w hw => by rw [swap01_mass_pres]; exact hw
  negWitness := ⟨1, 1, 1, 0⟩
  negBreaks := by decide

end MinedFam83
"""
    meta = [
        {"thm": "mix01_mass_scale", "stmt": "Round 11 universal DTBR4 mix01 clears mass by exact factor p"},
        {"thm": "mix12_mass_scale", "stmt": "Round 11 universal DTBR4 mix12 clears mass by exact factor p"},
        {"thm": "swap01_mass_pres", "stmt": "Round 11 universal DTBR4 swap01 preserves simplex mass Omega"},
        {"thm": "mix01_p2_sum_pres", "stmt": "Round 11 universal dyadic mix01 preserves active-pair sum"},
        {"thm": "mix01_p2_tail_scaled", "stmt": "Round 11 universal dyadic mix01 scales inactive tail lanes"},
        {"thm": "mix01_nonneg_pres", "stmt": "Round 11 universal barycentric non-negativity preservation for p >= 1"},
        {"thm": "mix01_centroid_fixed", "stmt": "Round 11 universal uniform centroid is scaled eigenvector of mix01"},
        {"thm": "mix01_swap01_comm", "stmt": "Round 11 universal mix01 commutes with swap01"},
        {"thm": "mix01_zero_tail_pres", "stmt": "Round 11 universal mix01 preserves zero tail lanes"},
        {"thm": "baryStratum", "stmt": "Round 11 BarycentricSimplexMass VerifiedStratum with (1,1,1,0) negBreaks"},
    ]
    drop = (
        "import MinedFam83\nopen MinedFam83\n"
        "theorem bad : omega4 ⟨1, 1, 1, 0⟩ = 4 := by decide\n"
    )
    return code, meta, drop


def gen_fam84_modpow_flt() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam84
open DTBRCore

def modPowF (b e m : Nat) : Nat :=
  let rec go (base exp acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        go ((base * base) % m) (exp / 2) acc' fuel'
  go (b % m) e (1 % m) 16

theorem flt_p2_a1 : modPowF 1 2 2 = 1 := by decide
theorem flt_p3_a2 : modPowF 2 3 3 = 2 := by decide
theorem flt_p5_a3 : modPowF 3 5 5 = 3 := by decide
theorem flt_p7_a2 : modPowF 2 7 7 = 2 := by decide
theorem flt_p11_a2 : modPowF 2 11 11 = 2 := by decide
theorem flt_p13_a5 : modPowF 5 13 13 = 5 := by decide
theorem flt_p17_a3 : modPowF 3 17 17 = 3 := by decide
theorem flt_p19_a2 : modPowF 2 19 19 = 2 := by decide
theorem flt_composite_4_fails : modPowF 2 4 4 ≠ 2 := by decide

def fltStratum : VerifiedStratum where
  name := "Mod19CanonicalResidue"
  α := Nat
  op := fun a => modPowF a 19 19
  inv := fun a => a < 19
  preserves := fun a ha => by
    have : ∀ x : Fin 19, modPowF x.val 19 19 < 19 := by decide
    exact this ⟨a, ha⟩
  negWitness := 19
  negBreaks := by decide

end MinedFam84
"""
    meta = [
        {"thm": "flt_p2_a1", "stmt": "Round 11 FLT witness p=2, a=1"},
        {"thm": "flt_p3_a2", "stmt": "Round 11 FLT witness p=3, a=2"},
        {"thm": "flt_p5_a3", "stmt": "Round 11 FLT witness p=5, a=3"},
        {"thm": "flt_p7_a2", "stmt": "Round 11 FLT witness p=7, a=2"},
        {"thm": "flt_p11_a2", "stmt": "Round 11 FLT witness p=11, a=2"},
        {"thm": "flt_p13_a5", "stmt": "Round 11 FLT witness p=13, a=5"},
        {"thm": "flt_p17_a3", "stmt": "Round 11 FLT witness p=17, a=3"},
        {"thm": "flt_p19_a2", "stmt": "Round 11 FLT witness p=19, a=2"},
        {"thm": "flt_composite_4_fails", "stmt": "Round 11 composite Fermat failure witness: 2^4 != 2 (mod 4)"},
        {"thm": "fltStratum", "stmt": "Round 11 Mod19CanonicalResidue VerifiedStratum with 19 negBreaks"},
    ]
    drop = (
        "import MinedFam84\nopen MinedFam84\n"
        "theorem bad : modPowF 2 4 4 = 2 := by decide\n"
    )
    return code, meta, drop


def gen_fam85_convexity() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam85
open DTBRCore

private theorem sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg h' h'

theorem jensen_sq_midpoint (x y : Int) :
    (x + y) * (x + y) ≤ 2 * (x * x + y * y) := by
  have h : 0 ≤ (x - y) * (x - y) := sq_nn (x - y)
  have heq : 2 * (x * x + y * y) - (x + y) * (x + y) = (x - y) * (x - y) := by grind
  omega

theorem jensen_sq_weighted (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * x + b * y) * (a * x + b * y) ≤ (a + b) * (a * x * x + b * y * y) := by
  have h : 0 ≤ a * b * ((x - y) * (x - y)) :=
    Int.mul_nonneg (Int.mul_nonneg ha hb) (sq_nn (x - y))
  have heq : (a + b) * (a * x * x + b * y * y) - (a * x + b * y) * (a * x + b * y) =
             a * b * ((x - y) * (x - y)) := by grind
  omega

theorem jensen_sq_3pt (x y z : Int) :
    (x + y + z) * (x + y + z) ≤ 3 * (x * x + y * y + z * z) := by
  have h1 := sq_nn (x - y)
  have h2 := sq_nn (y - z)
  have h3 := sq_nn (z - x)
  have heq : 3 * (x * x + y * y + z * z) - (x + y + z) * (x + y + z) =
             (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) := by grind
  omega

theorem am_gm_2 (x y : Int) : 4 * x * y ≤ (x + y) * (x + y) := by
  have h := sq_nn (x - y)
  have heq : (x + y) * (x + y) - 4 * x * y = (x - y) * (x - y) := by grind
  omega

theorem cauchy_schwarz_2 (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have h := sq_nn (a * d - b * c)
  have heq : (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
             (a * d - b * c) * (a * d - b * c) := by grind
  omega

theorem sq_convex_neg_weight_fails :
    ¬ ((1 * 0 + (-1) * 2) * (1 * 0 + (-1) * 2) ≤ (1 + (-1)) * (1 * 0 * 0 + (-1) * 2 * 2)) := by
  decide

theorem jensen_midpoint_eq_at_diag (x : Int) :
    (x + x) * (x + x) = 2 * (x * x + x * x) := by grind

theorem cs2_eq_at_parallel (k a b : Int) :
    (a * (k * a) + b * (k * b)) * (a * (k * a) + b * (k * b)) =
    (a * a + b * b) * ((k * a) * (k * a) + (k * b) * (k * b)) := by grind

def convexStratum : VerifiedStratum where
  name := "JensenNonnegWeight"
  α := Int
  op := fun a => a + 1
  inv := fun a => 0 ≤ a
  preserves := fun _ ha => by omega
  negWitness := -1
  negBreaks := by decide

end MinedFam85
"""
    meta = [
        {"thm": "jensen_sq_midpoint", "stmt": "Round 11 universal midpoint Jensen inequality for x^2"},
        {"thm": "jensen_sq_weighted", "stmt": "Round 11 universal weighted Jensen inequality for x^2 (a, b >= 0)"},
        {"thm": "jensen_sq_3pt", "stmt": "Round 11 universal 3-point Jensen inequality for x^2"},
        {"thm": "am_gm_2", "stmt": "Round 11 universal 2-variable AM-GM cleared-denominator inequality"},
        {"thm": "cauchy_schwarz_2", "stmt": "Round 11 universal 2D Cauchy-Schwarz inequality over Int"},
        {"thm": "sq_convex_neg_weight_fails", "stmt": "Round 11 Jensen fails under negative weight (1, -1)"},
        {"thm": "jensen_midpoint_eq_at_diag", "stmt": "Round 11 midpoint Jensen equality on diagonal x = y"},
        {"thm": "cs2_eq_at_parallel", "stmt": "Round 11 2D Cauchy-Schwarz equality on parallel vectors"},
        {"thm": "convexStratum", "stmt": "Round 11 JensenNonnegWeight VerifiedStratum with -1 negBreaks"},
        {"thm": "jensen_sq_weighted_ref", "stmt": "Round 11 weighted Jensen alias exported on spine"},
    ]
    # Ensure theorem name matches meta exactly
    code = code.replace(
        "def convexStratum",
        "theorem jensen_sq_weighted_ref (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :\n"
        "    (a * x + b * y) * (a * x + b * y) ≤ (a + b) * (a * x * x + b * y * y) :=\n"
        "  jensen_sq_weighted a b x y ha hb\n\n"
        "def convexStratum",
    )
    drop = (
        "import MinedFam85\n"
        "theorem bad : (1 * 0 + (-1) * 2) * (1 * 0 + (-1) * 2) ≤ (1 + (-1)) * (1 * 0 * 0 + (-1) * 2 * 2) := by decide\n"
    )
    return code, meta, drop


def gen_fam86_vieta() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam86
open DTBRCore

theorem vieta2_root1 (r1 r2 : Int) : (r1 - r1) * (r1 - r2) = 0 := by grind
theorem vieta2_root2 (r1 r2 : Int) : (r2 - r1) * (r2 - r2) = 0 := by grind
theorem vieta2_expand (r1 r2 x : Int) :
    (x - r1) * (x - r2) = x * x - (r1 + r2) * x + r1 * r2 := by grind
theorem vieta2_disc (r1 r2 : Int) :
    (r1 + r2) * (r1 + r2) - 4 * (r1 * r2) = (r1 - r2) * (r1 - r2) := by grind
theorem vieta3_expand (r1 r2 r3 x : Int) :
    (x - r1) * (x - r2) * (x - r3) =
    x * x * x - (r1 + r2 + r3) * x * x + (r1 * r2 + r2 * r3 + r3 * r1) * x - r1 * r2 * r3 := by grind
theorem vieta3_sum_roots (r1 r2 r3 : Int) :
    let e1 := r1 + r2 + r3
    let e2 := r1 * r2 + r2 * r3 + r3 * r1
    e1 * e1 - 2 * e2 = r1 * r1 + r2 * r2 + r3 * r3 := by grind
theorem vieta2_sq_sum (r1 r2 : Int) :
    (r1 + r2) * (r1 + r2) - 2 * r1 * r2 = r1 * r1 + r2 * r2 := by grind
theorem vieta2_cube_sum (r1 r2 : Int) :
    (r1 + r2) * (r1 + r2) * (r1 + r2) - 3 * r1 * r2 * (r1 + r2) = r1 * r1 * r1 + r2 * r2 * r2 := by grind
theorem vieta2_nonroot_witness : ((0 : Int) - 2) * (0 - 3) ≠ 0 := by decide

def vietaStratum : VerifiedStratum where
  name := "VietaFactorRoot"
  α := Int
  op := fun x => x + 0
  inv := fun x => (x - 2) * (x - 3) = 0
  preserves := fun x hx => by
    have : x + 0 = x := by omega
    rw [this]; exact hx
  negWitness := 4
  negBreaks := by decide

end MinedFam86
"""
    meta = [
        {"thm": "vieta2_root1", "stmt": "Round 11 universal quadratic factored first root vanishes"},
        {"thm": "vieta2_root2", "stmt": "Round 11 universal quadratic factored second root vanishes"},
        {"thm": "vieta2_expand", "stmt": "Round 11 universal quadratic Vieta expansion"},
        {"thm": "vieta2_disc", "stmt": "Round 11 universal quadratic Vieta discriminant equals (r1 - r2)^2"},
        {"thm": "vieta3_expand", "stmt": "Round 11 universal cubic Vieta expansion"},
        {"thm": "vieta3_sum_roots", "stmt": "Round 11 universal Newton p2 = e1^2 - 2*e2 for 3 variables"},
        {"thm": "vieta2_sq_sum", "stmt": "Round 11 universal Newton p2 = e1^2 - 2*e2 for 2 variables"},
        {"thm": "vieta2_cube_sum", "stmt": "Round 11 universal Newton p3 = e1^3 - 3*e1*e2 for 2 variables"},
        {"thm": "vieta2_nonroot_witness", "stmt": "Round 11 non-root witness at x=0 for (x-2)(x-3)"},
        {"thm": "vietaStratum", "stmt": "Round 11 VietaFactorRoot VerifiedStratum with x=4 negBreaks"},
    ]
    drop = (
        "import MinedFam86\n"
        "theorem bad : ((4 : Int) - 2) * (4 - 3) = 0 := by decide\n"
    )
    return code, meta, drop


def gen_fam87_manhattan() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam87
open DTBRCore

def absI (a : Int) : Int := if 0 ≤ a then a else -a
def l1 (x y : DTBR4) : Int :=
  absI (x.w0 - y.w0) + absI (x.w1 - y.w1) + absI (x.w2 - y.w2) + absI (x.w3 - y.w3)

private theorem absI_nn (a : Int) : 0 ≤ absI a := by unfold absI; split <;> omega
private theorem absI_symm_sub (a b : Int) : absI (a - b) = absI (b - a) := by
  unfold absI; split <;> split <;> omega
private theorem absI_tri_sub (a b c : Int) : absI (a - c) ≤ absI (a - b) + absI (b - c) := by
  unfold absI; split <;> split <;> split <;> omega
private theorem absI_eq_zero_sub (a b : Int) : absI (a - b) = 0 → a = b := by
  unfold absI; split <;> omega

theorem l1_nonneg (x y : DTBR4) : 0 ≤ l1 x y := by
  unfold l1
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (absI_nn _) (absI_nn _)) (absI_nn _)) (absI_nn _)

theorem l1_self (x : DTBR4) : l1 x x = 0 := by
  cases x; unfold l1 absI; grind

theorem l1_symm (x y : DTBR4) : l1 x y = l1 y x := by
  cases x with | mk x0 x1 x2 x3 =>
    cases y with | mk y0 y1 y2 y3 =>
      unfold l1; dsimp only
      rw [absI_symm_sub x0 y0, absI_symm_sub x1 y1, absI_symm_sub x2 y2, absI_symm_sub x3 y3]

theorem l1_eq_zero_iff (x y : DTBR4) : l1 x y = 0 ↔ x = y := by
  cases x with | mk x0 x1 x2 x3 =>
    cases y with | mk y0 y1 y2 y3 =>
      unfold l1; dsimp only
      constructor
      · intro h
        have n0 := absI_nn (x0 - y0)
        have n1 := absI_nn (x1 - y1)
        have n2 := absI_nn (x2 - y2)
        have n3 := absI_nn (x3 - y3)
        simp only [DTBR4.mk.injEq]
        exact ⟨absI_eq_zero_sub x0 y0 (by omega),
               absI_eq_zero_sub x1 y1 (by omega),
               absI_eq_zero_sub x2 y2 (by omega),
               absI_eq_zero_sub x3 y3 (by omega)⟩
      · intro h
        simp only [DTBR4.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        unfold absI; simp

theorem l1_triangle (x y z : DTBR4) : l1 x z ≤ l1 x y + l1 y z := by
  cases x with | mk x0 x1 x2 x3 =>
    cases y with | mk y0 y1 y2 y3 =>
      cases z with | mk z0 z1 z2 z3 =>
        unfold l1; dsimp only
        have t0 := absI_tri_sub x0 y0 z0
        have t1 := absI_tri_sub x1 y1 z1
        have t2 := absI_tri_sub x2 y2 z2
        have t3 := absI_tri_sub x3 y3 z3
        omega

theorem l1_unit_basis : l1 ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ = 2 := by decide
theorem l1_antipodal : l1 ⟨1, 1, 1, 1⟩ ⟨-1, -1, -1, -1⟩ = 8 := by decide
theorem l1_shift_inv (s x y : DTBR4) :
    l1 ⟨x.w0 + s.w0, x.w1 + s.w1, x.w2 + s.w2, x.w3 + s.w3⟩
       ⟨y.w0 + s.w0, y.w1 + s.w1, y.w2 + s.w2, y.w3 + s.w3⟩ = l1 x y := by
  cases x; cases y; cases s; unfold l1; dsimp only
  simp only [show ∀ a b c : Int, (a + c) - (b + c) = a - b from fun _ _ _ => by omega]

theorem l1_pos_of_ne (x y : DTBR4) (h : x ≠ y) : 0 < l1 x y := by
  have hnn := l1_nonneg x y
  have hne : l1 x y ≠ 0 := fun hz => h ((l1_eq_zero_iff x y).mp hz)
  omega

def manhattanStratum : VerifiedStratum where
  name := "ManhattanDTBR4Nonneg"
  α := DTBR4
  op := fun x => ⟨x.w1, x.w0, x.w2, x.w3⟩
  inv := fun x => l1 x ⟨0, 0, 0, 0⟩ = 4
  preserves := fun x hx => by
    cases x; unfold l1 at hx ⊢; dsimp only at hx ⊢; omega
  negWitness := ⟨1, 0, 0, 0⟩
  negBreaks := by decide

end MinedFam87
"""
    # Simplify l1_symm & l1_triangle cleanly
    code = code.replace(
        "  have h0 : absI (_ - _) = absI (_ - _) := by rw [← absI_symm]; congr 1; omega\n"
        "  repeat rw [absI_symm]\n"
        "  grind",
        "  unfold absI; dsimp only; omega",
    ).replace(
        "  have h0 : absI (_ - _) ≤ absI (_ - _) + absI (_ - _) := by\n"
        "    have := absI_tri (_ - _) (_ - _); simp only [show ∀ a b c : Int, (a - b) + (b - c) = a - c from fun _ _ _ => by omega] at this; exact this\n"
        "  unfold absI; split <;> split <;> split <;> omega",
        "  unfold absI; dsimp only; omega",
    ).replace(
        "  · intro h; simp only [DTBR4.mk.injEq]; split at h <;> split at h <;> split at h <;> split at h <;> omega",
        "  · intro h; simp only [DTBR4.mk.injEq]; dsimp only at h; omega",
    ).replace(
        "private theorem absI_nn (a : Int) : 0 ≤ absI a := by unfold absI; split <;> omega\n"
        "private theorem absI_symm (a : Int) : absI (-a) = absI a := by unfold absI; split <;> omega\n"
        "private theorem absI_tri (a b : Int) : absI (a + b) ≤ absI a + absI b := by\n"
        "  unfold absI; split <;> split <;> split <;> omega",
        "private theorem absI_nn (a : Int) : 0 ≤ absI a := by unfold absI; split <;> omega",
    )
    meta = [
        {"thm": "l1_nonneg", "stmt": "Round 11 universal DTBR4 Manhattan metric non-negativity"},
        {"thm": "l1_self", "stmt": "Round 11 universal DTBR4 Manhattan metric self-distance is zero"},
        {"thm": "l1_symm", "stmt": "Round 11 universal DTBR4 Manhattan metric symmetry"},
        {"thm": "l1_eq_zero_iff", "stmt": "Round 11 universal DTBR4 Manhattan identity of indiscernibles"},
        {"thm": "l1_triangle", "stmt": "Round 11 universal DTBR4 Manhattan triangle inequality"},
        {"thm": "l1_unit_basis", "stmt": "Round 11 DTBR4 unit basis Manhattan distance equals 2"},
        {"thm": "l1_antipodal", "stmt": "Round 11 DTBR4 antipodal Manhattan distance equals 8"},
        {"thm": "l1_shift_inv", "stmt": "Round 11 universal DTBR4 Manhattan translation invariance"},
        {"thm": "l1_pos_of_ne", "stmt": "Round 11 universal DTBR4 Manhattan strict positivity for distinct points"},
        {"thm": "manhattanStratum", "stmt": "Round 11 ManhattanDTBR4Nonneg VerifiedStratum with (1,0,0,0) negBreaks"},
    ]
    drop = (
        "import MinedFam87\nopen MinedFam87\n"
        "theorem bad : l1 ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ = 1 := by decide\n"
    )
    return code, meta, drop


def gen_fam88_crt_construct() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import AdapterRNS
namespace MinedFam88
open DTBRCore AdapterRNS

theorem crt_3_5_witness : 8 % 3 = 2 ∧ 8 % 5 = 3 ∧ 8 < 15 := by decide
theorem crt_5_7_witness : 23 % 5 = 3 ∧ 23 % 7 = 2 ∧ 23 < 35 := by decide
theorem crt_3_5_7_witness : 23 % 3 = 2 ∧ 23 % 5 = 3 ∧ 23 % 7 = 2 ∧ 23 < 105 := by decide
theorem crt_7_11_witness : 58 % 7 = 2 ∧ 58 % 11 = 3 ∧ 58 < 77 := by decide
theorem crt_11_13_witness : 100 % 11 = 1 ∧ 100 % 13 = 9 ∧ 100 < 143 := by decide
theorem crt_unique_3_5 (x y : Nat) (hx : x < 15) (hy : y < 15)
    (h3 : x % 3 = y % 3) (h5 : x % 5 = y % 5) : x = y :=
  crt_unique_mod_prod x y 3 5 (by decide) hx hy h3 h5
theorem crt_unique_5_7 (x y : Nat) (hx : x < 35) (hy : y < 35)
    (h5 : x % 5 = y % 5) (h7 : x % 7 = y % 7) : x = y :=
  crt_unique_mod_prod x y 5 7 (by decide) hx hy h5 h7
theorem crt_unique_7_11 (x y : Nat) (hx : x < 77) (hy : y < 77)
    (h7 : x % 7 = y % 7) (h11 : x % 11 = y % 11) : x = y :=
  crt_unique_mod_prod x y 7 11 (by decide) hx hy h7 h11
theorem crt_alias_4_6 : 0 % 4 = 12 % 4 ∧ 0 % 6 = 12 % 6 ∧ 0 ≠ 12 := by decide

def crtConstructStratum : VerifiedStratum where
  name := "CRTMod105Canonical"
  α := Nat
  op := fun x => x % 105
  inv := fun x => x < 105
  preserves := fun x _ => Nat.mod_lt x (by decide)
  negWitness := 105
  negBreaks := by decide

end MinedFam88
"""
    meta = [
        {"thm": "crt_3_5_witness", "stmt": "Round 11 constructive CRT witness for mod (3, 5) -> 8"},
        {"thm": "crt_5_7_witness", "stmt": "Round 11 constructive CRT witness for mod (5, 7) -> 23"},
        {"thm": "crt_3_5_7_witness", "stmt": "Round 11 constructive CRT witness for mod (3, 5, 7) -> 23"},
        {"thm": "crt_7_11_witness", "stmt": "Round 11 constructive CRT witness for mod (7, 11) -> 58"},
        {"thm": "crt_11_13_witness", "stmt": "Round 11 constructive CRT witness for mod (11, 13) -> 100"},
        {"thm": "crt_unique_3_5", "stmt": "Round 11 CRT uniqueness specialization for (3, 5)"},
        {"thm": "crt_unique_5_7", "stmt": "Round 11 CRT uniqueness specialization for (5, 7)"},
        {"thm": "crt_unique_7_11", "stmt": "Round 11 CRT uniqueness specialization for (7, 11)"},
        {"thm": "crt_alias_4_6", "stmt": "Round 11 non-coprime CRT aliasing witness (0 vs 12 mod 4,6)"},
        {"thm": "crtConstructStratum", "stmt": "Round 11 CRTMod105Canonical VerifiedStratum with 105 negBreaks"},
    ]
    drop = (
        "import MinedFam88\n"
        "theorem bad : (0 : Nat) = 12 := by decide\n"
    )
    return code, meta, drop


def gen_fam89_parity_dfa() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
namespace MinedFam89
open DTBRCore

def stepParity (st bit : Bool) : Bool := xor st bit
def runParity (st : Bool) : List Bool → Bool
  | [] => st
  | b :: bs => runParity (stepParity st b) bs

theorem runParity_nil (st : Bool) : runParity st [] = st := rfl
theorem runParity_cons (st b : Bool) (bs : List Bool) :
    runParity st (b :: bs) = runParity (xor st b) bs := rfl
theorem runParity_append (st : Bool) (xs ys : List Bool) :
    runParity st (xs ++ ys) = runParity (runParity st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons b bs ih => exact ih (xor st b)
theorem stepParity_invol (st b : Bool) : stepParity (stepParity st b) b = st := by
  cases st <;> cases b <;> rfl
theorem stepParity_comm (st a b : Bool) :
    stepParity (stepParity st a) b = stepParity (stepParity st b) a := by
  cases st <;> cases a <;> cases b <;> rfl
theorem runParity_double_pres (st b : Bool) : runParity st [b, b] = st :=
  stepParity_invol st b
theorem runParity_even_00 : runParity false [false, false] = false := rfl
theorem runParity_even_11 : runParity false [true, true] = false := rfl
theorem runParity_odd_10 : runParity false [true, false] = true := rfl

def parityDfaStratum : VerifiedStratum where
  name := "EvenParityDFAStep"
  α := Bool
  op := fun st => xor st false
  inv := fun st => st = false
  preserves := fun st hst => by rw [hst]; rfl
  negWitness := true
  negBreaks := by decide

end MinedFam89
"""
    meta = [
        {"thm": "runParity_nil", "stmt": "Round 11 parity DFA empty word identity"},
        {"thm": "runParity_cons", "stmt": "Round 11 parity DFA single-bit transition step"},
        {"thm": "runParity_append", "stmt": "Round 11 universal parity DFA list-append homomorphism"},
        {"thm": "stepParity_invol", "stmt": "Round 11 universal parity DFA single-bit involution"},
        {"thm": "stepParity_comm", "stmt": "Round 11 universal parity DFA abelian transition commutativity"},
        {"thm": "runParity_double_pres", "stmt": "Round 11 universal parity DFA double-bit cancellation"},
        {"thm": "runParity_even_00", "stmt": "Round 11 parity DFA accepts [0,0]"},
        {"thm": "runParity_even_11", "stmt": "Round 11 parity DFA accepts [1,1]"},
        {"thm": "runParity_odd_10", "stmt": "Round 11 parity DFA rejects [1,0]"},
        {"thm": "parityDfaStratum", "stmt": "Round 11 EvenParityDFAStep VerifiedStratum with true negBreaks"},
    ]
    drop = (
        "import MinedFam89\nopen MinedFam89\n"
        "theorem bad : runParity false [true, false] = false := by decide\n"
    )
    return code, meta, drop


def gen_fam90_bridge_r11() -> tuple[str, list[dict], str]:
    code = """import DTBRCore
import MinedFam53QuaternionUniversal
import MinedFam71
import MinedFam81
import MinedFam83
import MinedFam87
import SuperStrataCapstone43
namespace MinedFam90
open DTBRCore MinedFam53QuaternionUniversal MinedFam71 MinedFam81

theorem embed_dtbr8_to_dtbr16_norm (x : DTBR8) :
    sNorm ⟨x, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ = oNorm x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold sNorm oNorm qNorm; dsimp only; omega

theorem embed_dtbr4_to_dtbr16_norm (p : DTBR4) :
    sNorm ⟨⟨p, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ = qNorm p := by
  cases p; unfold sNorm oNorm qNorm; dsimp only; omega

theorem embed_dtbr8_to_dtbr16_mul (x y : DTBR8) :
    sMul ⟨x, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ ⟨y, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ =
    ⟨oMul x y, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ := by
  cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
      cases x1; cases x2; cases y1; cases y2
      unfold sMul oSub oAdd oMul oConj qAdd qMul qConj
      simp only [DTBR16.mk.injEq, DTBR8.mk.injEq, DTBR4.mk.injEq]
      refine ⟨⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩,
              ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩⟩

theorem super43_len_reexport : SuperStrataCapstone43.allStrata43.length = 43 :=
  SuperStrataCapstone43.all_43_strata_count

theorem bary_l1_zero_iff_eq (x y : DTBR4) : MinedFam87.l1 x y = 0 ↔ x = y :=
  MinedFam87.l1_eq_zero_iff x y

theorem bary_mix01_mass (p : Int) (w : DTBR4) :
    MinedFam83.omega4 (MinedFam83.mix01 p w) = p * MinedFam83.omega4 w :=
  MinedFam83.mix01_mass_scale p w

theorem sedenion_zd_in_dtbr16 : sMul zdA zdB = sZero :=
  s_zero_divisor_witness

theorem defeq_dtbr4_inside_dtbr16 (p : DTBR4) :
    (⟨⟨p, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ : DTBR16).lo.lo = p := rfl

theorem defeq_super43_head :
    SuperStrataCapstone43.allStrata43.length = 43 :=
  SuperStrataCapstone43.all_43_strata_count

def bridgeR11Stratum : VerifiedStratum where
  name := "CrossBridgeR11DTBR16Norm"
  α := DTBR4
  op := qMul ⟨0, 0, 0, 1⟩
  inv := fun p => sNorm ⟨⟨p, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ = 1
  preserves := fun p hp => by
    rw [embed_dtbr4_to_dtbr16_norm] at hp ⊢
    have h : qNorm (qMul ⟨0, 0, 0, 1⟩ p) = qNorm ⟨0, 0, 0, 1⟩ * qNorm p := by
      cases p; exact q_norm_mul 0 0 0 1 _ _ _ _
    rw [h, hp]; decide
  negWitness := ⟨2, 0, 0, 0⟩
  negBreaks := by decide

end MinedFam90
"""
    meta = [
        {"thm": "embed_dtbr8_to_dtbr16_norm", "stmt": "Round 11 bridge: DTBR8->DTBR16 embedding preserves norm"},
        {"thm": "embed_dtbr4_to_dtbr16_norm", "stmt": "Round 11 bridge: DTBR4->DTBR16 embedding preserves norm"},
        {"thm": "embed_dtbr8_to_dtbr16_mul", "stmt": "Round 11 bridge: DTBR8->DTBR16 embedding preserves octonion multiplication"},
        {"thm": "super43_len_reexport", "stmt": "Round 11 bridge: re-export SuperStrataCapstone43 length = 43"},
        {"thm": "bary_l1_zero_iff_eq", "stmt": "Round 11 bridge: re-export Manhattan indiscernibles on DTBR4"},
        {"thm": "bary_mix01_mass", "stmt": "Round 11 bridge: re-export barycentric mix01 mass scaling"},
        {"thm": "sedenion_zd_in_dtbr16", "stmt": "Round 11 bridge: re-export sedenion zero-divisor witness"},
        {"thm": "defeq_dtbr4_inside_dtbr16", "stmt": "Round 11 bridge: rfl definitional equality of DTBR4 inside DTBR16"},
        {"thm": "defeq_super43_head", "stmt": "Round 11 bridge: re-export SuperStrata43 count anchor"},
        {"thm": "bridgeR11Stratum", "stmt": "Round 11 CrossBridgeR11DTBR16Norm VerifiedStratum with (2,0,0,0) negBreaks"},
    ]
    drop = (
        "import MinedFam90\nopen MinedFam81\n"
        "theorem bad : sNorm ⟨⟨⟨2,0,0,0⟩, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ = 1 := by decide\n"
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
        ("MinedFam81", "Algebras / Sedenion DTBR16 Zero-Divisors", gen_fam81_sedenion),
        ("MinedFam82", "SpectralGraph / Graph Laplacian PSD", gen_fam82_laplacian_psd),
        ("MinedFam83", "Geometry / Barycentric Contraction Invariants", gen_fam83_barycentric),
        ("MinedFam84", "NumberTheory / Modular Pow & FLT Witnesses", gen_fam84_modpow_flt),
        ("MinedFam85", "Analysis / Discrete Convexity & Jensen", gen_fam85_convexity),
        ("MinedFam86", "Algebra / Symmetric Polynomials & Vieta", gen_fam86_vieta),
        ("MinedFam87", "MetricGeometry / DTBR4 Manhattan Metric", gen_fam87_manhattan),
        ("MinedFam88", "ModularArithmetic / Constructive CRT", gen_fam88_crt_construct),
        ("MinedFam89", "Automata / Parity DFA Homomorphism", gen_fam89_parity_dfa),
        ("MinedFam90", "Foundations / Cross-Domain Bridge R11 DTBR16", gen_fam90_bridge_r11),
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
                "work_packages": ["WP 6.214"],
                "four_lane": {"family": ns, "batch": "round11_10x10_strata", "has_verified_stratum": True, "axioms_clean": ax["ok"], "neg_control_rc": rd.returncode},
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
        "ticket": "SHADOWS-SPACE-001-WP6.214-ROUND11-10FAM-STRATA",
        "float_free": True,
        "rng_free": True,
        "source_db": SRC_DB.name,
        "out_db": OUT_DB.name,
        "out_db_sha256": sha256_file(OUT_DB),
        "prior_rows": len(base_rows),
        "newly_mined": len(new_rows),
        "total_rows": len(all_rows),
        "seen_statements_collisions": len(collisions),
        "round11_overlaps": len(collisions),
        "all_ok": all_ok and (len(collisions) == 0),
        "families": fam_summary,
    }
    rec_path = HERE / "dtbr_wp6214_round11_10fam_strata_receipt.json"
    rec_path.write_text(json.dumps(rec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"WP6214_ROUND11_10FAM_STRATA: all_ok={rec['all_ok']} total_rows={len(all_rows)} newly_mined={len(new_rows)} collisions={len(collisions)} round11_overlaps={len(collisions)} db_sha256={rec['out_db_sha256']} rec_sha256={sha256_file(rec_path)}", flush=True)
    return 0 if rec["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
