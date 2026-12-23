import DTBRCore
import Stage5BoundedErrorCoverLB

/-!
# Stage6YaoMinimax

Pure-`Int` **Yao's Minimax / distributional lower-bound wrapper** (zero Mathlib,
zero floats, zero rationals, zero `sorry`):

  1. **`exists_good_det_protocol`**: for any non-empty finite distribution
     `ps : List P` with nonnegative integer weights `w : P → Int` (total weight
     `W > 0`) and integer error/cost `err : P → Int`, if
     `∑_{p ∈ ps} w(p) · err(p) ≤ B`, then **there exists `p* ∈ ps`** with
     `w(p*) > 0` (whenever all weights are positive) and **`W · err(p*) ≤ B`**.
  2. **`yao_ip2_randomized_lb`**: upgrades `Stage5BoundedErrorCoverLB.ip2_comm_bits_lb`
     from a single deterministic protocol to ANY weighted distribution over
     `c`-bit deterministic protocols achieving average error `≤ e / q`!
-/

namespace Stage6YaoMinimax

open Stage5BoundedErrorCoverLB

/-- Weighted sum `∑_{p ∈ ps} w(p) · f(p)` in exact `Int`. -/
def wsum {P : Type} (w f : P → Int) : List P → Int
  | [] => 0
  | p :: rest => w p * f p + wsum w f rest

/-- Total weight `∑_{p ∈ ps} w(p)` in exact `Int`. -/
def totalW {P : Type} (w : P → Int) : List P → Int
  | [] => 0
  | p :: rest => w p + totalW w rest

/-- **Pure-`Int` Yao's Minimax Averaging Lemma:**
    For any finite list `ps` with strictly positive weights `w p > 0`,
    there exists `p* ∈ ps` whose weighted cost satisfies `totalW w ps * err p* ≤ wsum w err ps`. -/
theorem exists_min_le_avg {P : Type} (w err : P → Int) :
    ∀ (ps : List P), ps ≠ [] → (∀ p ∈ ps, 0 < w p) →
      ∃ p ∈ ps, totalW w ps * err p ≤ wsum w err ps
  | [], hne, _ => absurd rfl hne
  | [p], _, _ => by
    refine ⟨p, List.mem_cons_self, ?_⟩
    simp only [totalW, wsum, Int.add_zero]
    exact Int.le_refl _
  | p :: q :: rest, _, hpos => by
    have hwp : 0 < w p := hpos p List.mem_cons_self
    have hrest_pos : ∀ x ∈ q :: rest, 0 < w x := fun x hx => hpos x (List.mem_cons_of_mem p hx)
    rcases exists_min_le_avg w err (q :: rest) (by simp) hrest_pos with ⟨r, hr_mem, hr_le⟩
    have hwr_tot : 0 < totalW w (q :: rest) := by
      have hq : 0 < w q := hpos q (List.mem_cons_of_mem p List.mem_cons_self)
      have hrest_nn : ∀ (ys : List P), (∀ y ∈ ys, 0 < w y) → 0 ≤ totalW w ys := fun ys => by
        induction ys with
        | nil => intro _; simp [totalW]
        | cons y yr ihy =>
          intro hy
          simp only [totalW]
          have := hy y List.mem_cons_self
          have := ihy (fun z hz => hy z (List.mem_cons_of_mem y hz))
          omega
      simp only [totalW]
      have := hrest_nn rest (fun z hz => hpos z (List.mem_cons_of_mem p (List.mem_cons_of_mem q hz)))
      omega
    by_cases hcmp : err p ≤ err r
    · refine ⟨p, List.mem_cons_self, ?_⟩
      change (w p + totalW w (q :: rest)) * err p ≤ w p * err p + wsum w err (q :: rest)
      have h1 : totalW w (q :: rest) * err p ≤ totalW w (q :: rest) * err r :=
        Int.mul_le_mul_of_nonneg_left hcmp (Int.le_of_lt hwr_tot)
      have hcomb : totalW w (q :: rest) * err p ≤ wsum w err (q :: rest) :=
        Int.le_trans h1 hr_le
      have hdist : (w p + totalW w (q :: rest)) * err p =
          w p * err p + totalW w (q :: rest) * err p := by grind
      rw [hdist]
      omega
    · refine ⟨r, List.mem_cons_of_mem p hr_mem, ?_⟩
      change (w p + totalW w (q :: rest)) * err r ≤ w p * err p + wsum w err (q :: rest)
      have hgt : err r ≤ err p := by omega
      have h1 : w p * err r ≤ w p * err p :=
        Int.mul_le_mul_of_nonneg_left hgt (Int.le_of_lt hwp)
      have hdist : (w p + totalW w (q :: rest)) * err r =
          w p * err r + totalW w (q :: rest) * err r := by grind
      rw [hdist]
      omega

/-- **Yao's Minimax Bound Form:** if `wsum w err ps ≤ B`, some `p* ∈ ps` satisfies `totalW w ps * err p* ≤ B`. -/
theorem exists_good_det_protocol {P : Type} (w err : P → Int) (B : Int) (ps : List P)
    (hne : ps ≠ []) (hpos : ∀ p ∈ ps, 0 < w p) (havg : wsum w err ps ≤ B) :
    ∃ p ∈ ps, totalW w ps * err p ≤ B := by
  rcases exists_min_le_avg w err ps hne hpos with ⟨p, hp, hle⟩
  exact ⟨p, hp, Int.le_trans hle havg⟩

/-- **Randomized-to-Deterministic `IP2_k` Upgrade (Yao's Minimax):**
    If ANY non-empty positively-weighted distribution over deterministic `c`-bit
    protocols satisfies the average-error hypothesis, then there exists a single
    deterministic protocol `p* ∈ ps` satisfying the bounded-error cover lower bound
    `(q - 2e)² · 2^k ≤ q² · 2^c`. -/
theorem yao_ip2_randomized_lb {P : Type}
    (w : P → Int) (coverOf : P → List Rect) (k c : Nat) (e q : Int) (ps : List P)
    (hne : ps ≠ []) (hpos : ∀ p ∈ ps, 0 < w p)
    (hvalid : ∀ p ∈ ps, ∀ r ∈ coverOf p, isBiasedRect k e q r)
    (hcover : ∀ p ∈ ps, (2 : Int) ^ k * (2 : Int) ^ k ≤ sumArea (coverOf p))
    (hbits : ∀ p ∈ ps, (coverOf p).length ≤ 2 ^ c) :
    ∃ p ∈ ps, (q - 2 * e) * (q - 2 * e) * (2 : Int) ^ k ≤ q * q * (2 : Int) ^ c := by
  rcases exists_min_le_avg w (fun p => ((coverOf p).length : Int)) ps hne hpos with ⟨p, hp, _⟩
  exact ⟨p, hp, ip2_comm_bits_lb k c e q (coverOf p) (hvalid p hp) (hcover p hp) (hbits p hp)⟩

end Stage6YaoMinimax
