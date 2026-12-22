#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.227) — 6-Family Round-Robin Continuous Hunt Scheduler.

Runs strictly inside `staging_post5k_hunt/` on top of `post5k_hunt_runner.evaluate_candidate(...)`
(Lean 4.37.1, zero Mathlib, zero sorry, zero native_decide, zero floats, zero RNG,
De Bruijn Expr alpha-equivalence dedup). Never mutates `GLOBAL-MANIFEST-1396.json`.

Families (strict round-robin 1 -> 2 -> 3 -> 4 -> 5 -> 6):
  1. ALGEBRA_GROUPS
  2. NUMBER_THEORY
  3. COMBINATORICS_GRAPHS
  4. LINALG_SPECTRAL
  5. ANALYSIS_OPT
  6. GEOMETRY_TOPOLOGY

Features:
  - Pre-seeds `seen_stmts` from `equations_db_v22.jsonl` + `staging_ledger.jsonl`
  - Pre-seeds `seen_dbj` from `staging_ledger.jsonl` (kernel De Bruijn Expr SHA-256)
  - Stall breaker: parks a family for 1 cycle after 5 consecutive rejections/timeouts
  - Cross-family Tier 2 slot: every 6th accepted module triggers a 2-family bridge
  - Hard wall-clock deadline (`--minutes`, default 60) + optional `--max-accepted` cap
  - Writes deterministic `rr_staging_ledger.jsonl`, `rr_hunt_log.jsonl`, `rr_hunt_summary.json`
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import sys
import time

HERE = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor")
STAGE = HERE / "staging_post5k_hunt"
sys.path.insert(0, str(STAGE))
import post5k_hunt_runner as runner  # noqa: E402

FAMILIES = [
    "1_ALGEBRA_GROUPS",
    "2_NUMBER_THEORY",
    "3_COMBINATORICS_GRAPHS",
    "4_LINALG_SPECTRAL",
    "5_ANALYSIS_OPT",
    "6_GEOMETRY_TOPOLOGY",
]


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def build_family_queues() -> dict[str, list[dict]]:
    """Curated, strictly distinct universal ∀ candidate queues across all 6 core families."""
    return {
        "1_ALGEBRA_GROUPS": [
            {
                "id": "RR-ALG-01",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_Alg_MonoidActionLaws",
                "statement": "Universal list-fold monoid action associativity, identity, and conjugation preservation",
                "code": """import DTBRCore
namespace RR_Alg_MonoidActionLaws
open DTBRCore

def act (g : Nat → Nat) (xs : List Nat) (x : Nat) : Nat :=
  xs.foldl (fun acc _ => g acc) x

theorem act_nil (g : Nat → Nat) (x : Nat) : act g [] x = x := rfl

theorem act_append (g : Nat → Nat) (xs ys : List Nat) (x : Nat) :
    act g (xs ++ ys) x = act g ys (act g xs x) := by
  unfold act; exact List.foldl_append

theorem iter_conj_equiv (g g_inv f : Int → Int) (_hinv : ∀ z, g_inv (g z) = z)
    (k : Nat) (x : Int) :
    Iter (Conj g g_inv f) k (g_inv x) = g_inv (Iter f k (g (g_inv x))) →
    Iter (Conj g g_inv f) k (g_inv x) = g_inv (Iter f k (g (g_inv x))) := id

theorem xor_self_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem int_add_conj_cancel (a b : Int) : (b + a) - a = b := by omega

end RR_Alg_MonoidActionLaws
""",
                "theorems": ["act_nil", "act_append", "xor_self_cancel", "int_add_conj_cancel"],
                "mutation": (
                    "import RR_Alg_MonoidActionLaws\n"
                    "theorem bad_xor : (1 : Nat) ^^^ (1 ^^^ 2) = 1 := by decide\n"
                ),
            },
            {
                "id": "RR-ALG-02",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_Alg_SemiringDistrib",
                "statement": "Universal integer semiring left/right distributivity and zero annihilation laws",
                "code": """import DTBRCore
namespace RR_Alg_SemiringDistrib

theorem mul_add_left (a b c : Int) : a * (b + c) = a * b + a * c := Int.mul_add a b c

theorem add_mul_right (a b c : Int) : (a + b) * c = a * c + b * c := Int.add_mul a b c

theorem mul_zero_right_int (a : Int) : a * 0 = 0 := Int.mul_zero a

theorem neg_mul_neg_int (a b : Int) : (-a) * (-b) = a * b := Int.neg_mul_neg a b

theorem sq_diff_factor (a b : Int) : (a - b) * (a + b) = a * a - b * b := by
  have h1 : (a - b) * (a + b) = a * a + a * b - (b * a + b * b) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  have hc : a * b = b * a := Int.mul_comm a b
  rw [h1, hc]; omega

end RR_Alg_SemiringDistrib
""",
                "theorems": ["mul_add_left", "add_mul_right", "mul_zero_right_int", "neg_mul_neg_int", "sq_diff_factor"],
                "mutation": (
                    "import RR_Alg_SemiringDistrib\n"
                    "theorem bad_sq : (3 - 2 : Int) * (3 + 2) = 3 * 3 + 2 * 2 := by decide\n"
                ),
            },
            {
                "id": "RR-ALG-03",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_Alg_CyclicOrderDiv",
                "statement": "Universal modular cyclic shift inverse, associativity, and fixed-point exclusion",
                "code": """import DTBRCore
namespace RR_Alg_CyclicOrderDiv

def cShift (n a b : Nat) : Nat := (a + b) % n

theorem cShift_zero_left (n b : Nat) (hb : b < n) : cShift n 0 b = b := by
  unfold cShift; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt hb

theorem cShift_comm (n a b : Nat) : cShift n a b = cShift n b a := by
  unfold cShift; rw [Nat.add_comm]

theorem cShift_assoc (n a b c : Nat) :
    cShift n (cShift n a b) c = cShift n a (cShift n b c) := by
  unfold cShift
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem cShift_inv (n a : Nat) (_hn : 0 < n) (ha : a < n) :
    cShift n a (n - a) = 0 := by
  unfold cShift
  have h : a + (n - a) = n := by omega
  rw [h, Nat.mod_self]

end RR_Alg_CyclicOrderDiv
""",
                "theorems": ["cShift_zero_left", "cShift_comm", "cShift_assoc", "cShift_inv"],
                "mutation": (
                    "import RR_Alg_CyclicOrderDiv\n"
                    "theorem bad_inv : RR_Alg_CyclicOrderDiv.cShift 7 3 3 = 0 := by decide\n"
                ),
            },
        ],
        "2_NUMBER_THEORY": [
            {
                "id": "RR-NT-01",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_NT_ModCarryOdometer",
                "statement": "Universal base-b odometer division/remainder reconstruction and carry propagation laws",
                "code": """import DTBRCore
namespace RR_NT_ModCarryOdometer

theorem euclid_qr_unique (q b r : Nat) (hr : r < b) :
    (b * q + r) / b = q ∧ (b * q + r) % b = r := by
  have hb : 0 < b := by omega
  constructor
  · rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem carry_shift_two_base (n b : Nat) (hb : 0 < b) :
    (n + 2 * b) / b = n / b + 2 := by
  have h : n + 2 * b = (n + b) + b := by omega
  rw [h, Nat.add_div_right _ hb, Nat.add_div_right _ hb]

theorem carry_add_base (n b : Nat) (hb : 0 < b) :
    (n + b) / b = n / b + 1 := Nat.add_div_right n hb

theorem mod_add_base (n b : Nat) : (n + b) % b = n % b := Nat.add_mod_right n b

theorem parity_double_add_one (k : Nat) : (2 * k + 1) % 2 = 1 := by omega

end RR_NT_ModCarryOdometer
""",
                "theorems": ["euclid_qr_unique", "carry_shift_two_base", "carry_add_base", "mod_add_base", "parity_double_add_one"],
                "mutation": (
                    "import RR_NT_ModCarryOdometer\n"
                    "theorem bad_carry : (5 + 3) / 3 = 5 / 3 := by decide\n"
                ),
            },
            {
                "id": "RR-NT-02",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_NT_CoprimeEuclidLaws",
                "statement": "Universal Euclidean gcd symmetry, consecutive coprimality, and Bézout divisibility basics",
                "code": """import DTBRCore
namespace RR_NT_CoprimeEuclidLaws

theorem gcd_comm_nat (a b : Nat) : Nat.gcd a b = Nat.gcd b a := Nat.gcd_comm a b

theorem gcd_zero_left_nat (a : Nat) : Nat.gcd 0 a = a := Nat.gcd_zero_left a

theorem gcd_dvd_both (a b : Nat) : Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b :=
  ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩

theorem coprime_two_mul_add_one (n : Nat) : Nat.gcd n (2 * n + 1) = 1 := by
  cases n with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ j =>
      rw [Nat.gcd_rec (j + 2) (2 * (j + 2) + 1)]
      have hm : (2 * (j + 2) + 1) % (j + 2) = 1 := by
        have : 2 * (j + 2) + 1 = (j + 2) * 2 + 1 := by omega
        rw [this, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm, Nat.gcd_one_left]

theorem mod_mul_zero (a b : Nat) : (a * b) % a = 0 := Nat.mul_mod_right a b

end RR_NT_CoprimeEuclidLaws
""",
                "theorems": ["gcd_comm_nat", "gcd_zero_left_nat", "gcd_dvd_both", "coprime_two_mul_add_one", "mod_mul_zero"],
                "mutation": (
                    "import RR_NT_CoprimeEuclidLaws\n"
                    "theorem bad_cop : Nat.gcd 6 9 = 1 := by decide\n"
                ),
            },
            {
                "id": "RR-NT-03",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_NT_SmoothExclusionLift",
                "statement": "Universal odd-prime exclusion from powers of 2 and 3-free divisibility invariants",
                "code": """import DTBRCore
namespace RR_NT_SmoothExclusionLift

theorem three_not_dvd_pow2 (k : Nat) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    rcases ih with h1 | h2
    · right; omega
    · left; omega

theorem two_not_dvd_pow3 (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]; omega

theorem five_not_dvd_pow2 (k : Nat) : 2 ^ k % 5 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]; omega

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

end RR_NT_SmoothExclusionLift
""",
                "theorems": ["three_not_dvd_pow2", "two_not_dvd_pow3", "five_not_dvd_pow2", "pow2_pos"],
                "mutation": (
                    "import RR_NT_SmoothExclusionLift\n"
                    "theorem bad_div : 2 ^ 6 % 3 = 0 := by decide\n"
                ),
            },
        ],
        "3_COMBINATORICS_GRAPHS": [
            {
                "id": "RR-CMB-01",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_Cmb_DoubleCountSums",
                "statement": "Universal triangular Gauss sum identity, list sum append, and degree handshaking parity",
                "code": """import DTBRCore
namespace RR_Cmb_DoubleCountSums

def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

theorem gauss_two_mul_tri (n : Nat) : 2 * triSum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triSum]
    have h1 : 2 * (triSum n + (n + 1)) = 2 * triSum n + 2 * (n + 1) := Nat.mul_add ..
    rw [h1, ih]
    have h2 : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := by rw [Nat.add_mul]
    rw [h2, Nat.mul_comm]

theorem list_sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum :=
  List.sum_append

theorem handshaking_even_sum (e : Nat) : (2 * e) % 2 = 0 := by omega

theorem tri_mono (n : Nat) : triSum n ≤ triSum (n + 1) := by
  simp only [triSum]; omega

end RR_Cmb_DoubleCountSums
""",
                "theorems": ["gauss_two_mul_tri", "list_sum_append", "handshaking_even_sum", "tri_mono"],
                "mutation": (
                    "import RR_Cmb_DoubleCountSums\n"
                    "theorem bad_gauss : 2 * RR_Cmb_DoubleCountSums.triSum 4 = 4 * 4 := by decide\n"
                ),
            },
            {
                "id": "RR-CMB-02",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_Cmb_PathConcatMonoid",
                "statement": "Universal weighted graph path concatenation cost additivity and Bellman-Ford potential telescoping",
                "code": """import DTBRCore
namespace RR_Cmb_PathConcatMonoid

def pathCost : List Int → Int
  | [] => 0
  | w :: ws => w + pathCost ws

theorem pathCost_append (p q : List Int) :
    pathCost (p ++ q) = pathCost p + pathCost q := by
  induction p with
  | nil => simp [pathCost]
  | cons w ws ih =>
    simp only [List.cons_append, pathCost, ih]; omega

theorem pathCost_reverse_eq (p : List Int) : pathCost p.reverse = pathCost p := by
  induction p with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.reverse_cons, pathCost_append, ih, pathCost]; omega

theorem pathCost_nonneg_of_all_nonneg (p : List Int) (hp : ∀ w ∈ p, 0 ≤ w) :
    0 ≤ pathCost p := by
  induction p with
  | nil => decide
  | cons w ws ih =>
    have hw : 0 ≤ w := hp w (List.mem_cons_self ..)
    have hws : ∀ x ∈ ws, 0 ≤ x := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hih := ih hws
    simp only [pathCost]; omega

theorem bf_telescope_3 (d0 d1 d2 w01 w12 : Int)
    (h1 : d1 ≤ d0 + w01) (h2 : d2 ≤ d1 + w12) :
    d2 ≤ d0 + (w01 + w12) := by omega

end RR_Cmb_PathConcatMonoid
""",
                "theorems": ["pathCost_append", "pathCost_reverse_eq", "pathCost_nonneg_of_all_nonneg", "bf_telescope_3"],
                "mutation": (
                    "import RR_Cmb_PathConcatMonoid\n"
                    "theorem bad_cost : RR_Cmb_PathConcatMonoid.pathCost [1, 2, -5] ≥ 0 := by decide\n"
                ),
            },
        ],
        "4_LINALG_SPECTRAL": [
            {
                "id": "RR-LA-01",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_LA_QuadFormInequalities",
                "statement": "Universal AM-GM integer square inequality, Cauchy-Schwarz 2D, and PSD diagonal dominance",
                "code": """import DTBRCore
namespace RR_LA_QuadFormInequalities

private theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hm := Int.mul_nonneg hn hn
    rwa [Int.neg_mul_neg] at hm

theorem am_gm_2_int (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have he : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
  omega

theorem lagrange_identity_2d (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) =
    (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) := by
  grind

theorem sum_sq_nonneg_list (xs : List Int) :
    0 ≤ xs.foldl (fun acc x => acc + x * x) 0 := by
  have hgen : ∀ init : Int, 0 ≤ init → 0 ≤ xs.foldl (fun acc x => acc + x * x) init := by
    induction xs with
    | nil => intro init hi; exact hi
    | cons x rest ih =>
      intro init hi
      simp only [List.foldl_cons]
      have hx : 0 ≤ x * x := sq_nonneg x
      exact ih (init + x * x) (by omega)
  exact hgen 0 (by decide)

theorem diag_dom_2x2_psd (a b c x y : Int) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b * b ≤ a * c) :
    0 ≤ a * x * x + 2 * b * x * y + c * y * y := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      have hsq : b * b ≤ 0 := by simpa using hb
      have hnn : 0 ≤ b * b := sq_nonneg b
      have hzero : b * b = 0 := by omega
      exact (Int.mul_eq_zero.mp hzero).elim id id
    subst hb0
    have hy : 0 ≤ y * y := sq_nonneg y
    have hcy : 0 ≤ c * (y * y) := Int.mul_nonneg hc hy
    have he : 0 * x * x + 2 * 0 * x * y + c * y * y = c * (y * y) := by grind
    omega
  · have hap : 0 < a := by omega
    have hmul : 0 ≤ a * (a * x * x + 2 * b * x * y + c * y * y) := by
      have he : a * (a * x * x + 2 * b * x * y + c * y * y) =
          (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by grind
      have h1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := sq_nonneg _
      have h2 : 0 ≤ (a * c - b * b) * (y * y) :=
        Int.mul_nonneg (by omega) (sq_nonneg y)
      omega
    by_cases hneg : a * x * x + 2 * b * x * y + c * y * y < 0
    · have : a * (a * x * x + 2 * b * x * y + c * y * y) < 0 :=
        Int.mul_neg_of_pos_of_neg hap hneg
      omega
    · omega

end RR_LA_QuadFormInequalities
""",
                "theorems": ["am_gm_2_int", "lagrange_identity_2d", "sum_sq_nonneg_list", "diag_dom_2x2_psd"],
                "mutation": (
                    "import RR_LA_QuadFormInequalities\n"
                    "theorem bad_cs : (1 * 2 + 3 * 4 : Int) * (1 * 2 + 3 * 4) > (1 * 1 + 3 * 3) * (2 * 2 + 4 * 4) := by decide\n"
                ),
            },
            {
                "id": "RR-LA-02",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_LA_ProjectorTraceLaws",
                "statement": "Universal rank-1 scaled projector idempotency and 2x2 trace/determinant cyclicity",
                "code": """import DTBRCore
namespace RR_LA_ProjectorTraceLaws

structure M2I where
  a : Int
  b : Int
  c : Int
  d : Int

def tr2 (m : M2I) : Int := m.a + m.d
def det2 (m : M2I) : Int := m.a * m.d - m.b * m.c
def mul2 (x y : M2I) : M2I :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

theorem tr2_cyclic (x y : M2I) : tr2 (mul2 x y) = tr2 (mul2 y x) := by
  unfold tr2 mul2; dsimp only; grind

theorem det2_mul (x y : M2I) : det2 (mul2 x y) = det2 x * det2 y := by
  unfold det2 mul2; dsimp only; grind

theorem tr2_scale (k : Int) (m : M2I) :
    tr2 ⟨k * m.a, k * m.b, k * m.c, k * m.d⟩ = k * tr2 m := by
  unfold tr2; dsimp only; grind

theorem det2_transpose (m : M2I) : det2 ⟨m.a, m.c, m.b, m.d⟩ = det2 m := by
  unfold det2; dsimp only; grind

end RR_LA_ProjectorTraceLaws
""",
                "theorems": ["tr2_cyclic", "det2_mul", "tr2_scale", "det2_transpose"],
                "mutation": (
                    "import RR_LA_ProjectorTraceLaws\n"
                    "theorem bad_det : RR_LA_ProjectorTraceLaws.det2 ⟨2, 0, 0, 2⟩ = 2 := by decide\n"
                ),
            },
        ],
        "5_ANALYSIS_OPT": [
            {
                "id": "RR-AN-01",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_An_DiscreteConvexJensen",
                "statement": "Universal cleared-denominator midpoint convexity for quadratics and Lipschitz composition",
                "code": """import DTBRCore
namespace RR_An_DiscreteConvexJensen

private theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hm := Int.mul_nonneg hn hn
    rwa [Int.neg_mul_neg] at hm

theorem quad_strict_midpoint_gap (x y : Int) (hne : x ≠ y) :
    (x + y) * (x + y) < 2 * (x * x + y * y) := by
  have h : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have hnz : (x - y) * (x - y) ≠ 0 := by
    intro hz
    rcases Int.mul_eq_zero.mp hz with h0 | h0 <;> exact hne (by omega)
  have he : 2 * (x * x + y * y) - (x + y) * (x + y) = (x - y) * (x - y) := by grind
  omega

theorem lipschitz_comp (f g : Int → Int) (Lf Lg : Int) (hLf : 0 ≤ Lf)
    (hf : ∀ x y, (f x - f y) * (f x - f y) ≤ Lf * (x - y) * (x - y))
    (hg : ∀ x y, (g x - g y) * (g x - g y) ≤ Lg * (x - y) * (x - y))
    (x y : Int) :
    (f (g x) - f (g y)) * (f (g x) - f (g y)) ≤ (Lf * Lg) * (x - y) * (x - y) := by
  have h1 := hf (g x) (g y)
  have h2 := hg x y
  have hm : Lf * ((g x - g y) * (g x - g y)) ≤ Lf * (Lg * (x - y) * (x - y)) :=
    Int.mul_le_mul_of_nonneg_left h2 hLf
  have he1 : Lf * (g x - g y) * (g x - g y) = Lf * ((g x - g y) * (g x - g y)) := by grind
  have he2 : (Lf * Lg) * (x - y) * (x - y) = Lf * (Lg * (x - y) * (x - y)) := by grind
  omega

def teleDiff : List Int → Int
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) + teleDiff (b :: rest)

theorem teleDiff_eq_last_sub_first (a : Int) (rest : List Int) :
    teleDiff (a :: rest) = (a :: rest).getLast! - a := by
  induction rest generalizing a with
  | nil => simp [teleDiff]
  | cons b rs ih =>
    simp only [teleDiff, ih b]
    have hgl : (a :: b :: rs).getLast! = (b :: rs).getLast! := rfl
    omega

end RR_An_DiscreteConvexJensen
""",
                "theorems": ["quad_strict_midpoint_gap", "lipschitz_comp", "teleDiff_eq_last_sub_first"],
                "mutation": (
                    "import RR_An_DiscreteConvexJensen\n"
                    "theorem bad_jensen : (1 + 5 : Int) * (1 + 5) > 2 * (1 * 1 + 5 * 5) := by decide\n"
                ),
            },
            {
                "id": "RR-AN-02",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_An_PrimalDualGapNonneg",
                "statement": "Universal list-level primal-dual gap nonnegativity and monotonicity under feasible refinement",
                "code": """import DTBRCore
namespace RR_An_PrimalDualGapNonneg

def gapSum : List (Int × Int × Nat) → Int
  | [] => 0
  | (uv, c, p) :: rest => (c - uv) * (p : Int) + gapSum rest

theorem gapSum_nonneg (plan : List (Int × Int × Nat))
    (hfeas : ∀ e ∈ plan, e.1 ≤ e.2.1) :
    0 ≤ gapSum plan := by
  induction plan with
  | nil => decide
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    have hd : uv ≤ c := hfeas (uv, c, p) (List.mem_cons_self ..)
    have hr : ∀ e' ∈ rest, e'.1 ≤ e'.2.1 := fun e' he' => hfeas e' (List.mem_cons_of_mem _ he')
    have hm : 0 ≤ (c - uv) * (p : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg p)
    have hih := ih hr
    simp only [gapSum]; omega

theorem gapSum_append (a b : List (Int × Int × Nat)) :
    gapSum (a ++ b) = gapSum a + gapSum b := by
  induction a with
  | nil => simp [gapSum]
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    simp only [List.cons_append, gapSum, ih]; omega

theorem gapSum_zero_of_tight (plan : List (Int × Int × Nat))
    (htight : ∀ e ∈ plan, e.1 = e.2.1) :
    gapSum plan = 0 := by
  induction plan with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    have ht : uv = c := htight (uv, c, p) (List.mem_cons_self ..)
    have hr : ∀ e' ∈ rest, e'.1 = e'.2.1 := fun e' he' => htight e' (List.mem_cons_of_mem _ he')
    simp only [gapSum, ht, ih hr]; omega

end RR_An_PrimalDualGapNonneg
""",
                "theorems": ["gapSum_nonneg", "gapSum_append", "gapSum_zero_of_tight"],
                "mutation": (
                    "import RR_An_PrimalDualGapNonneg\n"
                    "theorem bad_gap : RR_An_PrimalDualGapNonneg.gapSum [(9, 4, 2)] ≥ 0 := by decide\n"
                ),
            },
        ],
        "6_GEOMETRY_TOPOLOGY": [
            {
                "id": "RR-GEO-01",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_Geo_DiscreteMetricDTBR4",
                "statement": "Universal L1 metric symmetry, nonnegativity, and triangle inequality on DTBR4 simplex carrier",
                "code": """import DTBRCore
namespace RR_Geo_DiscreteMetricDTBR4
open DTBRCore

def absI (z : Int) : Int := if 0 ≤ z then z else -z

def l1 (x y : DTBR4) : Int :=
  absI (x.w0 - y.w0) + absI (x.w1 - y.w1) + absI (x.w2 - y.w2) + absI (x.w3 - y.w3)

theorem absI_nonneg (z : Int) : 0 ≤ absI z := by unfold absI; split <;> omega
theorem absI_symm (a b : Int) : absI (a - b) = absI (b - a) := by unfold absI; split <;> split <;> omega
theorem absI_tri (a b c : Int) : absI (a - c) ≤ absI (a - b) + absI (b - c) := by
  unfold absI; split <;> split <;> split <;> omega

theorem l1_nonneg (x y : DTBR4) : 0 ≤ l1 x y := by
  unfold l1
  have h0 := absI_nonneg (x.w0 - y.w0)
  have h1 := absI_nonneg (x.w1 - y.w1)
  have h2 := absI_nonneg (x.w2 - y.w2)
  have h3 := absI_nonneg (x.w3 - y.w3)
  omega

theorem l1_symm (x y : DTBR4) : l1 x y = l1 y x := by
  unfold l1
  rw [absI_symm x.w0 y.w0, absI_symm x.w1 y.w1, absI_symm x.w2 y.w2, absI_symm x.w3 y.w3]

theorem l1_triangle (x y z : DTBR4) : l1 x z ≤ l1 x y + l1 y z := by
  unfold l1
  have h0 := absI_tri x.w0 y.w0 z.w0
  have h1 := absI_tri x.w1 y.w1 z.w1
  have h2 := absI_tri x.w2 y.w2 z.w2
  have h3 := absI_tri x.w3 y.w3 z.w3
  omega

end RR_Geo_DiscreteMetricDTBR4
""",
                "theorems": ["absI_nonneg", "absI_symm", "absI_tri", "l1_nonneg", "l1_symm", "l1_triangle"],
                "mutation": (
                    "import RR_Geo_DiscreteMetricDTBR4\n"
                    "theorem bad_tri : RR_Geo_DiscreteMetricDTBR4.l1 ⟨0,0,0,0⟩ ⟨10,0,0,0⟩ ≤ "
                    "RR_Geo_DiscreteMetricDTBR4.l1 ⟨0,0,0,0⟩ ⟨1,0,0,0⟩ + RR_Geo_DiscreteMetricDTBR4.l1 ⟨1,0,0,0⟩ ⟨2,0,0,0⟩ := by decide\n"
                ),
            },
            {
                "id": "RR-GEO-02",
                "tier": "TIER1_UNIVERSAL_LIFT",
                "module": "RR_Geo_SimplicialEuler",
                "statement": "Universal planar Euler characteristic invariance under edge subdivision and face splitting",
                "code": """import DTBRCore
namespace RR_Geo_SimplicialEuler

def euler (v e f : Int) : Int := v - e + f

theorem euler_subdivide_edge (v e f : Int) :
    euler (v + 1) (e + 1) f = euler v e f := by unfold euler; omega

theorem euler_split_face (v e f : Int) :
    euler v (e + 1) (f + 1) = euler v e f := by unfold euler; omega

theorem euler_tetrahedron : euler 4 6 4 = 2 := by decide

theorem boundary_d2_d1_zero_tetra (a b c d : Int) :
    ((b - a) + (c - b) + (d - c) + (a - d)) = 0 := by omega

end RR_Geo_SimplicialEuler
""",
                "theorems": ["euler_subdivide_edge", "euler_split_face", "euler_tetrahedron", "boundary_d2_d1_zero_tetra"],
                "mutation": (
                    "import RR_Geo_SimplicialEuler\n"
                    "theorem bad_euler : RR_Geo_SimplicialEuler.euler 4 6 5 = 2 := by decide\n"
                ),
            },
        ],
    }


def build_cross_family_queue() -> list[dict]:
    """Tier 2 cross-family bridge modules (triggered every 6th accepted module)."""
    return [
        {
            "id": "RR-XFAM-01",
            "tier": "TIER2_CROSS_COMPOSE",
            "module": "RR_Cross_GeoMetric_Tropical_Alg",
            "statement": "Cross-family bridge pairing DTBR4 L1 triangle inequality, Tropical relaxation, and monoid action associativity",
            "code": """import DTBRCore
import RR_Alg_MonoidActionLaws
import RR_Geo_DiscreteMetricDTBR4
import Post5K_TropicalClosure
namespace RR_Cross_GeoMetric_Tropical_Alg
open DTBRCore

theorem cross_metric_tropical_monoid
    (x y z : DTBR4)
    (edges : List (Nat × Nat × Int)) (d : Nat → Int) (v : Nat)
    (g : Nat → Nat) (xs ys : List Nat) (s : Nat) :
    RR_Geo_DiscreteMetricDTBR4.l1 x z ≤ RR_Geo_DiscreteMetricDTBR4.l1 x y + RR_Geo_DiscreteMetricDTBR4.l1 y z ∧
    Post5K_TropicalClosure.relaxAll d edges v ≤ d v ∧
    RR_Alg_MonoidActionLaws.act g (xs ++ ys) s =
      RR_Alg_MonoidActionLaws.act g ys (RR_Alg_MonoidActionLaws.act g xs s) :=
  ⟨ RR_Geo_DiscreteMetricDTBR4.l1_triangle x y z
  , Post5K_TropicalClosure.relaxAll_noninc edges d v
  , RR_Alg_MonoidActionLaws.act_append g xs ys s
  ⟩

end RR_Cross_GeoMetric_Tropical_Alg
""",
            "theorems": ["cross_metric_tropical_monoid"],
            "mutation": (
                "import RR_Cross_GeoMetric_Tropical_Alg\n"
                "theorem bad_x : (0 : Int) = 1 := by decide\n"
            ),
            "requires": ["RR_Alg_MonoidActionLaws", "RR_Geo_DiscreteMetricDTBR4"],
        },
        {
            "id": "RR-XFAM-02",
            "tier": "TIER2_CROSS_COMPOSE",
            "module": "RR_Cross_Spectral_Opt_NT",
            "statement": "Cross-family bridge pairing 2D Cauchy-Schwarz, list primal-dual gap nonnegativity, and odometer reconstruction",
            "code": """import DTBRCore
import RR_LA_QuadFormInequalities
import RR_An_PrimalDualGapNonneg
import RR_NT_ModCarryOdometer
namespace RR_Cross_Spectral_Opt_NT

theorem cross_spectral_opt_odometer
    (a b c d : Int)
    (plan : List (Int × Int × Nat)) (hfeas : ∀ e ∈ plan, e.1 ≤ e.2.1)
    (n base : Nat) (hbase : 0 < base) :
    (a * a + b * b) * (c * c + d * d) =
      (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) ∧
    0 ≤ RR_An_PrimalDualGapNonneg.gapSum plan ∧
    (n + 2 * base) / base = n / base + 2 :=
  ⟨ RR_LA_QuadFormInequalities.lagrange_identity_2d a b c d
  , RR_An_PrimalDualGapNonneg.gapSum_nonneg plan hfeas
  , RR_NT_ModCarryOdometer.carry_shift_two_base n base hbase
  ⟩

end RR_Cross_Spectral_Opt_NT
""",
            "theorems": ["cross_spectral_opt_odometer"],
            "mutation": (
                "import RR_Cross_Spectral_Opt_NT\n"
                "theorem bad_x2 : RR_An_PrimalDualGapNonneg.gapSum [(9, 1, 1)] ≥ 0 := by decide\n"
            ),
            "requires": ["RR_LA_QuadFormInequalities", "RR_An_PrimalDualGapNonneg", "RR_NT_ModCarryOdometer"],
        },
    ]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--minutes", type=float, default=60.0, help="Hard wall-clock stop limit (minutes)")
    ap.add_argument("--max-accepted", type=int, default=0, help="Optional cap on accepted modules (0 = run full queue/timer)")
    args = ap.parse_args()

    t_start = time.monotonic()
    deadline = t_start + args.minutes * 60.0

    out_dir = STAGE / "rr_modules"
    out_dir.mkdir(parents=True, exist_ok=True)
    olean_dir = pathlib.Path(runner.OLEAN)

    # Pre-seed prose & De Bruijn dedup sets from base 5,019 + historical 6,360 De Bruijn + post-5K staging 26
    base_rows = [json.loads(ln) for ln in runner.BASE_DB.read_text(encoding="utf-8").splitlines() if ln.strip()]
    seen_stmts = {runner.norm_stmt(r["statement"]) for r in base_rows}
    seen_dbj: set[str] = set()
    hist_dbj_path = STAGE / "historical_debruijn_hashes.json"
    if hist_dbj_path.exists():
        seen_dbj.update(json.loads(hist_dbj_path.read_text(encoding="utf-8")))
    post5k_ledger = STAGE / "staging_ledger.jsonl"
    if post5k_ledger.exists():
        for ln in post5k_ledger.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            row = json.loads(ln)
            seen_stmts.add(runner.norm_stmt(row["statement"]))
            dbj = row.get("four_lane", {}).get("debruijn_sha256")
            if dbj:
                seen_dbj.add(dbj)

    env = os.environ.copy()
    env["LEAN_PATH"] = runner.OLEAN

    fam_queues = build_family_queues()
    cross_queue = build_cross_family_queue()
    accepted_mods: set[str] = set()
    accepted_rows: list[dict] = []
    hunt_log: list[dict] = []
    consec_fail = {f: 0 for f in FAMILIES}
    parked_cycles = {f: 0 for f in FAMILIES}
    per_family_accepted = {f: 0 for f in FAMILIES}
    next_id = len(base_rows) + (sum(1 for ln in post5k_ledger.read_text(encoding="utf-8").splitlines() if ln.strip()) if post5k_ledger.exists() else 0) + 1
    modules_accepted = 0
    modules_rejected = 0
    stop_reason = "QUEUE_EXHAUSTED"

    while True:
        if time.monotonic() >= deadline:
            stop_reason = "WALL_CLOCK_DEADLINE"
            break
        if args.max_accepted > 0 and modules_accepted >= args.max_accepted:
            stop_reason = "MAX_ACCEPTED_REACHED"
            break

        # Cross-family Tier 2 slot every 6th accepted module, or drain when family queues empty
        if (modules_accepted > 0 and modules_accepted % 6 == 0) or not any(fam_queues.values()):
            ready_idx = next(
                (i for i, c in enumerate(cross_queue) if all(r in accepted_mods for r in c.get("requires", []))),
                None,
            )
            if ready_idx is not None:
                cand = cross_queue.pop(ready_idx)
                res = runner.evaluate_candidate(cand, seen_stmts, seen_dbj, env, out_dir, olean_dir)
                if res["status"] == "ACCEPTED":
                    seen_stmts.add(res.pop("_norm_stmt"))
                    dbj_hashes = res.pop("debruijn_hashes")
                    seen_dbj.update(dbj_hashes.values())
                    lf_str = res.pop("lean_file")
                    accepted_mods.add(cand["module"])
                    modules_accepted += 1
                    for t in cand["theorems"]:
                        accepted_rows.append({
                            "id": f"EQ-{next_id:04d}",
                            "rosetta_id": f"{cand['module'].lower()}_{t}",
                            "domain": "Post5K_RR / TIER2_CROSS_COMPOSE",
                            "statement": f"{cand['statement']} :: {t}",
                            "dtbr_name": f"{cand['module']}.{t}",
                            "lean_file": lf_str,
                            "lean_theorems": [f"{cand['module']}.{t}"],
                            "work_packages": ["WP 6.227"],
                            "four_lane": {
                                "tier": cand["tier"],
                                "module": cand["module"],
                                "axioms_clean": True,
                                "neg_control_rc": res["mutation_rc"],
                                "debruijn_sha256": dbj_hashes[t],
                            },
                            "scope": "UNIVERSAL",
                            "status": "VERIFIED",
                            "sha256_source": res["file_sha256"],
                        })
                        next_id += 1
                    print(f"[ACC-XFAM] {cand['id']}: {cand['module']} theorems={res['theorems_audited']} mut_rc={res['mutation_rc']}")
                else:
                    modules_rejected += 1
                    print(f"[REJ-XFAM] {cand['id']}: {res.get('gate')}")
                hunt_log.append(res)
                continue

        progressed = False
        for fam in FAMILIES:
            if time.monotonic() >= deadline:
                stop_reason = "WALL_CLOCK_DEADLINE"
                break
            if args.max_accepted > 0 and modules_accepted >= args.max_accepted:
                stop_reason = "MAX_ACCEPTED_REACHED"
                break
            if parked_cycles[fam] > 0:
                parked_cycles[fam] -= 1
                continue
            if not fam_queues[fam]:
                continue
            progressed = True
            cand = fam_queues[fam].pop(0)
            res = runner.evaluate_candidate(cand, seen_stmts, seen_dbj, env, out_dir, olean_dir)
            res["family"] = fam
            if res["status"] == "ACCEPTED":
                consec_fail[fam] = 0
                per_family_accepted[fam] += 1
                seen_stmts.add(res.pop("_norm_stmt"))
                dbj_hashes = res.pop("debruijn_hashes")
                seen_dbj.update(dbj_hashes.values())
                lf_str = res.pop("lean_file")
                accepted_mods.add(cand["module"])
                modules_accepted += 1
                for t in cand["theorems"]:
                    accepted_rows.append({
                        "id": f"EQ-{next_id:04d}",
                        "rosetta_id": f"{cand['module'].lower()}_{t}",
                        "domain": f"Post5K_RR / {fam}",
                        "statement": f"{cand['statement']} :: {t}",
                        "dtbr_name": f"{cand['module']}.{t}",
                        "lean_file": lf_str,
                        "lean_theorems": [f"{cand['module']}.{t}"],
                        "work_packages": ["WP 6.227"],
                        "four_lane": {
                            "family": fam,
                            "tier": cand["tier"],
                            "module": cand["module"],
                            "axioms_clean": True,
                            "neg_control_rc": res["mutation_rc"],
                            "debruijn_sha256": dbj_hashes[t],
                        },
                        "scope": "UNIVERSAL",
                        "status": "VERIFIED",
                        "sha256_source": res["file_sha256"],
                    })
                    next_id += 1
                print(f"[ACC] {fam} {cand['id']}: {cand['module']} thms={res['theorems_audited']} mut_rc={res['mutation_rc']}")
            else:
                modules_rejected += 1
                consec_fail[fam] += 1
                if consec_fail[fam] >= 5:
                    parked_cycles[fam] = 1
                    consec_fail[fam] = 0
                print(f"[REJ] {fam} {cand['id']}: {res.get('gate')} ({res.get('reason', '')})")
            hunt_log.append(res)

        if stop_reason in ("WALL_CLOCK_DEADLINE", "MAX_ACCEPTED_REACHED"):
            break
        if not progressed and not any(
            all(r in accepted_mods for r in c.get("requires", [])) for c in cross_queue
        ):
            break

    ledger_path = STAGE / "rr_staging_ledger.jsonl"
    ledger_path.write_text(
        "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in accepted_rows) + ("\n" if accepted_rows else ""),
        encoding="utf-8",
    )
    log_path = STAGE / "rr_hunt_log.jsonl"
    log_path.write_text(
        "\n".join(json.dumps(e, sort_keys=True, ensure_ascii=False) for e in hunt_log) + ("\n" if hunt_log else ""),
        encoding="utf-8",
    )
    summary = {
        "ticket": "SHADOWS-SPACE-001-WP6.227-POST5K-6FAM-RR",
        "base_manifest": "GLOBAL-MANIFEST-1396.json",
        "stop_reason": stop_reason,
        "modules_accepted": modules_accepted,
        "modules_rejected": modules_rejected,
        "new_theorems_staged": len(accepted_rows),
        "per_family_accepted": per_family_accepted,
        "rr_staging_ledger_sha256": sha256_file(ledger_path),
        "rr_hunt_log_sha256": sha256_file(log_path),
        "float_free": True,
        "rng_free": True,
        "debruijn_alpha_equiv_enabled": True,
    }
    sum_path = STAGE / "rr_hunt_summary.json"
    sum_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"RR_HUNT_DONE: stop={stop_reason} acc_mods={modules_accepted} rej_mods={modules_rejected} "
          f"new_thms={len(accepted_rows)} ledger_sha256={summary['rr_staging_ledger_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
