import CoreRat
import ConcreteInstances
import MultiGenOre
import CoupledInstances

/-!
# Convergent Formal Power Series with Rational Radius Bounds (Pure Core Lean 4.34.1)

A first choice-free step toward analytic function spaces in core Lean:
we define `ConvFPS := { f : FPS // HasRatRadius f }`, where `HasRatRadius f`
asserts the existence of rational constants `M ≥ 0, R ≥ 0` such that
`|f(n)| ≤ M · R^n` for all `n : Nat` (implying absolute convergence on `|x| < 1/R`).

We prove that `ConvFPS` is closed under addition, `Q`-scaling, differentiation `D`,
and arbitrary nonzero dilations `S_c`, instantiate a choice-free `CoreDDModuleCtx`
and `CorePushforward.OreAction` of `Q⟨D, S_{c₁}, …, S_{c_k}⟩` on `ConvFPS`,
prove `expFPS` and geometric series belong to `ConvFPS`, and prove an all-words
pushforward theorem on `ConvFPS`.

Zero Mathlib, zero Std/Batteries, zero `Classical.choice`, zero `sorry`.
-/

namespace CoreConcrete

-- ============================================================================
-- Section 1: Order and Absolute Value on Q (choice-free)
-- ============================================================================

namespace Q

/-- Rational inequality `a ≤ b` defined via cross-multiplication with positive denominators. -/
def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Rational absolute value `|a|`. -/
def abs (a : Q) : Q where
  num := (a.num.natAbs : Int)
  den := a.den
  den_pos := a.den_pos
  coprime := by
    have h : ((a.num.natAbs : Int)).natAbs = a.num.natAbs := Int.natAbs_natCast a.num.natAbs
    rw [h]
    exact a.coprime

/-- Rational maximum `max a b` (decidable via cross-multiplication). -/
def max (a b : Q) : Q :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then b else a

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_lt.mpr a.den_pos

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have ha : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (den_pos_int a)
  have hc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_pos_int c)
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have h12 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
    have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    rw [e1, ← e3]
    exact Int.le_trans h1 (e2 ▸ h2)
  exact Int.le_of_mul_le_mul_right h12 hb

theorem le_zero_iff (a : Q) : le Q.zero a ↔ (0 : Int) ≤ a.num := by
  unfold le
  show (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ (0 : Int) ≤ a.num
  rw [Int.zero_mul, Int.mul_one]

theorem abs_nonneg (a : Q) : le Q.zero (abs a) := by
  rw [le_zero_iff]
  exact Int.natCast_nonneg a.num.natAbs

theorem abs_zero : abs Q.zero = Q.zero := by
  apply Q.ext <;> rfl

theorem le_max_left (a b : Q) : le a (max a b) := by
  unfold max
  if h : a.num * (b.den : Int) ≤ b.num * (a.den : Int) then
    simp [h]; exact h
  else
    simp [h]; exact le_refl a

theorem le_max_right (a b : Q) : le b (max a b) := by
  unfold max
  if h : a.num * (b.den : Int) ≤ b.num * (a.den : Int) then
    simp [h]; exact le_refl b
  else
    simp [h]
    unfold le
    exact Int.le_of_lt (Int.lt_of_not_ge h)

theorem mk'_le_iff {n : Int} {d : Nat} (hd : 0 < d) (b : Q) :
    le (Q.mk' n d hd) b ↔ n * (b.den : Int) ≤ b.num * (d : Int) := by
  unfold le
  have hmk := Q.mk'_num_den n d hd
  have hd_pos : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hq_pos : (0 : Int) < ((Q.mk' n d hd).den : Int) := den_pos_int (Q.mk' n d hd)
  constructor
  · intro h
    have h1 : (Q.mk' n d hd).num * (b.den : Int) * (d : Int) ≤ b.num * ((Q.mk' n d hd).den : Int) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd_pos)
    have e1 : (Q.mk' n d hd).num * (b.den : Int) * (d : Int) = (Q.mk' n d hd).num * (d : Int) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    have e2 : b.num * ((Q.mk' n d hd).den : Int) * (d : Int) = b.num * (d : Int) * ((Q.mk' n d hd).den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((Q.mk' n d hd).den : Int), ← Int.mul_assoc]
    rw [e1, hmk, e2] at h1
    have e3 : n * ((Q.mk' n d hd).den : Int) * (b.den : Int) = n * (b.den : Int) * ((Q.mk' n d hd).den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((Q.mk' n d hd).den : Int), ← Int.mul_assoc]
    rw [e3] at h1
    exact Int.le_of_mul_le_mul_right h1 hq_pos
  · intro h
    have h1 : n * (b.den : Int) * ((Q.mk' n d hd).den : Int) ≤ b.num * (d : Int) * ((Q.mk' n d hd).den : Int) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hq_pos)
    have e1 : n * (b.den : Int) * ((Q.mk' n d hd).den : Int) = n * ((Q.mk' n d hd).den : Int) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    have e2 : b.num * (d : Int) * ((Q.mk' n d hd).den : Int) = b.num * ((Q.mk' n d hd).den : Int) * (d : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d : Int), ← Int.mul_assoc]
    rw [e1, ← hmk, e2] at h1
    have e3 : (Q.mk' n d hd).num * (d : Int) * (b.den : Int) = (Q.mk' n d hd).num * (b.den : Int) * (d : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d : Int), ← Int.mul_assoc]
    rw [e3] at h1
    exact Int.le_of_mul_le_mul_right h1 hd_pos

theorem le_mk'_iff (a : Q) {n : Int} {d : Nat} (hd : 0 < d) :
    le a (Q.mk' n d hd) ↔ a.num * (d : Int) ≤ n * (a.den : Int) := by
  unfold le
  have hmk := Q.mk'_num_den n d hd
  have hd_pos : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hq_pos : (0 : Int) < ((Q.mk' n d hd).den : Int) := den_pos_int (Q.mk' n d hd)
  constructor
  · intro h
    have h1 : a.num * ((Q.mk' n d hd).den : Int) * (d : Int) ≤ (Q.mk' n d hd).num * (a.den : Int) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd_pos)
    have e1 : a.num * ((Q.mk' n d hd).den : Int) * (d : Int) = a.num * (d : Int) * ((Q.mk' n d hd).den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((Q.mk' n d hd).den : Int), ← Int.mul_assoc]
    have e2 : (Q.mk' n d hd).num * (a.den : Int) * (d : Int) = (Q.mk' n d hd).num * (d : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    rw [e1, e2, hmk] at h1
    have e3 : n * ((Q.mk' n d hd).den : Int) * (a.den : Int) = n * (a.den : Int) * ((Q.mk' n d hd).den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((Q.mk' n d hd).den : Int), ← Int.mul_assoc]
    rw [e3] at h1
    exact Int.le_of_mul_le_mul_right h1 hq_pos
  · intro h
    have h1 : a.num * (d : Int) * ((Q.mk' n d hd).den : Int) ≤ n * (a.den : Int) * ((Q.mk' n d hd).den : Int) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hq_pos)
    have e1 : a.num * (d : Int) * ((Q.mk' n d hd).den : Int) = a.num * ((Q.mk' n d hd).den : Int) * (d : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d : Int), ← Int.mul_assoc]
    have e2 : n * (a.den : Int) * ((Q.mk' n d hd).den : Int) = n * ((Q.mk' n d hd).den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    rw [e1, e2, ← hmk] at h1
    have e3 : (Q.mk' n d hd).num * (d : Int) * (a.den : Int) = (Q.mk' n d hd).num * (a.den : Int) * (d : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d : Int), ← Int.mul_assoc]
    rw [e3] at h1
    exact Int.le_of_mul_le_mul_right h1 hd_pos

theorem mk'_le_mk'_iff {n₁ n₂ : Int} {d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    le (Q.mk' n₁ d₁ hd₁) (Q.mk' n₂ d₂ hd₂) ↔ n₁ * (d₂ : Int) ≤ n₂ * (d₁ : Int) := by
  rw [mk'_le_iff]
  have hmk := Q.mk'_num_den n₂ d₂ hd₂
  have hd₂_pos : (0 : Int) < (d₂ : Int) := Int.ofNat_lt.mpr hd₂
  have hq₂_pos : (0 : Int) < ((Q.mk' n₂ d₂ hd₂).den : Int) := den_pos_int (Q.mk' n₂ d₂ hd₂)
  constructor
  · intro h
    have h1 : n₁ * ((Q.mk' n₂ d₂ hd₂).den : Int) * (d₂ : Int) ≤ (Q.mk' n₂ d₂ hd₂).num * (d₁ : Int) * (d₂ : Int) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd₂_pos)
    have e1 : n₁ * ((Q.mk' n₂ d₂ hd₂).den : Int) * (d₂ : Int) = n₁ * (d₂ : Int) * ((Q.mk' n₂ d₂ hd₂).den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((Q.mk' n₂ d₂ hd₂).den : Int), ← Int.mul_assoc]
    have e2 : (Q.mk' n₂ d₂ hd₂).num * (d₁ : Int) * (d₂ : Int) = (Q.mk' n₂ d₂ hd₂).num * (d₂ : Int) * (d₁ : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d₁ : Int), ← Int.mul_assoc]
    rw [e1, e2, hmk] at h1
    have e3 : n₂ * ((Q.mk' n₂ d₂ hd₂).den : Int) * (d₁ : Int) = n₂ * (d₁ : Int) * ((Q.mk' n₂ d₂ hd₂).den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm ((Q.mk' n₂ d₂ hd₂).den : Int), ← Int.mul_assoc]
    rw [e3] at h1
    exact Int.le_of_mul_le_mul_right h1 hq₂_pos
  · intro h
    have h1 : n₁ * (d₂ : Int) * ((Q.mk' n₂ d₂ hd₂).den : Int) ≤ n₂ * (d₁ : Int) * ((Q.mk' n₂ d₂ hd₂).den : Int) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hq₂_pos)
    have e1 : n₁ * (d₂ : Int) * ((Q.mk' n₂ d₂ hd₂).den : Int) = n₁ * ((Q.mk' n₂ d₂ hd₂).den : Int) * (d₂ : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d₂ : Int), ← Int.mul_assoc]
    have e2 : n₂ * (d₁ : Int) * ((Q.mk' n₂ d₂ hd₂).den : Int) = n₂ * ((Q.mk' n₂ d₂ hd₂).den : Int) * (d₁ : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d₁ : Int), ← Int.mul_assoc]
    rw [e1, e2, ← hmk] at h1
    have e3 : (Q.mk' n₂ d₂ hd₂).num * (d₂ : Int) * (d₁ : Int) = (Q.mk' n₂ d₂ hd₂).num * (d₁ : Int) * (d₂ : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (d₂ : Int), ← Int.mul_assoc]
    rw [e3] at h1
    exact Int.le_of_mul_le_mul_right h1 hd₂_pos

theorem add_le_add {a b c d : Q} (hab : le a b) (hcd : le c d) :
    le (Q.add a c) (Q.add b d) := by
  unfold Q.add
  rw [mk'_le_mk'_iff]
  have h1 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) +
            (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (c.den : Int) ((b.den : Int) * (d.den : Int)),
          Int.mul_assoc, Int.mul_comm (d.den : Int) (c.den : Int)]
    · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a.den : Int) ((b.den : Int) * (d.den : Int))]
      congr 1
      rw [Int.mul_comm (b.den : Int) (d.den : Int), Int.mul_assoc (d.den : Int), Int.mul_comm (b.den : Int) (a.den : Int)]
  have h2 : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (d.den : Int) ((a.den : Int) * (c.den : Int)),
          Int.mul_assoc, Int.mul_comm (c.den : Int) (d.den : Int)]
    · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.den : Int) ((a.den : Int) * (c.den : Int))]
      congr 1
      rw [Int.mul_comm (a.den : Int) (c.den : Int), Int.mul_assoc (c.den : Int), Int.mul_comm (a.den : Int) (b.den : Int)]
  rw [h1, h2]
  have hcd_nn : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (den_pos_int c)) (Int.le_of_lt (den_pos_int d))
  have hab_nn : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (den_pos_int a)) (Int.le_of_lt (den_pos_int b))
  exact Int.add_le_add
    (Int.mul_le_mul_of_nonneg_right hab hcd_nn)
    (Int.mul_le_mul_of_nonneg_right hcd hab_nn)

theorem mul_le_mul_of_nonneg {a b c d : Q}
    (ha : le Q.zero a) (hc : le Q.zero c) (hab : le a b) (hcd : le c d) :
    le (Q.mul a c) (Q.mul b d) := by
  unfold Q.mul
  rw [mk'_le_mk'_iff]
  have ha0 : (0 : Int) ≤ a.num := (le_zero_iff a).mp ha
  have hc0 : (0 : Int) ≤ c.num := (le_zero_iff c).mp hc
  have hb0 : (0 : Int) ≤ b.num := (le_zero_iff b).mp (le_trans ha hab)
  have hd0 : (0 : Int) ≤ d.num := (le_zero_iff d).mp (le_trans hc hcd)
  rw [Int.natCast_mul, Int.natCast_mul]
  have e1 : a.num * c.num * ((b.den : Int) * (d.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by
    rw [Int.mul_assoc a.num, Int.mul_assoc a.num, ← Int.mul_assoc c.num (b.den : Int),
        Int.mul_comm c.num (b.den : Int), Int.mul_assoc (b.den : Int)]
  have e2 : b.num * d.num * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by
    rw [Int.mul_assoc b.num, Int.mul_assoc b.num, ← Int.mul_assoc d.num (a.den : Int),
        Int.mul_comm d.num (a.den : Int), Int.mul_assoc (a.den : Int)]
  rw [e1, e2]
  have h1 : (a.num * (b.den : Int)) * (c.num * (d.den : Int)) ≤
            (b.num * (a.den : Int)) * (c.num * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc0 (Int.le_of_lt (den_pos_int d)))
  have h2 : (b.num * (a.den : Int)) * (c.num * (d.den : Int)) ≤
            (b.num * (a.den : Int)) * (d.num * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg hb0 (Int.le_of_lt (den_pos_int a)))
  exact Int.le_trans h1 h2

theorem abs_add_le (a b : Q) : le (abs (Q.add a b)) (Q.add (abs a) (abs b)) := by
  unfold Q.add
  rw [le_mk'_iff]
  have hmk := Q.mk'_num_den (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  let q := Q.mk' (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  show (q.num.natAbs : Int) * ((a.den * b.den : Nat) : Int) ≤
       ((a.num.natAbs : Int) * (b.den : Int) + (b.num.natAbs : Int) * (a.den : Int)) * (q.den : Int)
  have hnatAbs : ((q.num * ((a.den * b.den : Nat) : Int)).natAbs : Int) =
                 (q.num.natAbs : Int) * ((a.den * b.den : Nat) : Int) := by
    rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_natCast]
  rw [← hnatAbs, hmk, Int.natAbs_mul, Int.natCast_mul, Int.natAbs_natCast]
  have htri : ((a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int) ≤
              (a.num.natAbs : Int) * (b.den : Int) + (b.num.natAbs : Int) * (a.den : Int) := by
    have hle : (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs ≤
               (a.num * (b.den : Int)).natAbs + (b.num * (a.den : Int)).natAbs :=
      Int.natAbs_add_le _ _
    have hle' : ((a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int) ≤
                ((a.num * (b.den : Int)).natAbs : Int) + ((b.num * (a.den : Int)).natAbs : Int) := by
      rw [← Int.natCast_add]
      exact Int.ofNat_le.mpr hle
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natCast_mul, Int.natCast_mul,
        Int.natAbs_natCast, Int.natAbs_natCast] at hle'
    exact hle'
  exact Int.mul_le_mul_of_nonneg_right htri (Int.le_of_lt (den_pos_int q))

theorem abs_mul (a b : Q) : abs (Q.mul a b) = Q.mul (abs a) (abs b) := by
  apply Q.eq_iff.mpr
  unfold Q.mul
  let q1 := Q.mk' (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  let q2 := Q.mk' ((a.num.natAbs : Int) * (b.num.natAbs : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  have h1 := Q.mk'_num_den (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  have h2 := Q.mk'_num_den ((a.num.natAbs : Int) * (b.num.natAbs : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  have h1abs : (q1.num.natAbs : Int) * ((a.den * b.den : Nat) : Int) =
               ((a.num.natAbs : Int) * (b.num.natAbs : Int)) * (q1.den : Int) := by
    have ha : ((q1.num * ((a.den * b.den : Nat) : Int)).natAbs : Int) =
              (((a.num * b.num) * (q1.den : Int)).natAbs : Int) := by rw [h1]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_natCast (a.den * b.den), Int.natAbs_natCast q1.den,
        Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at ha
    exact ha
  have hmul : ((q1.num.natAbs : Int) * (q2.den : Int)) * ((a.den * b.den : Nat) : Int) =
              (q2.num * (q1.den : Int)) * ((a.den * b.den : Nat) : Int) := by
    calc ((q1.num.natAbs : Int) * (q2.den : Int)) * ((a.den * b.den : Nat) : Int)
        = ((q1.num.natAbs : Int) * ((a.den * b.den : Nat) : Int)) * (q2.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (q2.den : Int), ← Int.mul_assoc]
    _ = (((a.num.natAbs : Int) * (b.num.natAbs : Int)) * (q1.den : Int)) * (q2.den : Int) := by rw [h1abs]
    _ = (((a.num.natAbs : Int) * (b.num.natAbs : Int)) * (q2.den : Int)) * (q1.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (q1.den : Int), ← Int.mul_assoc]
    _ = (q2.num * ((a.den * b.den : Nat) : Int)) * (q1.den : Int) := by rw [← h2]
    _ = (q2.num * (q1.den : Int)) * ((a.den * b.den : Nat) : Int) := by
          rw [Int.mul_assoc, Int.mul_comm ((a.den * b.den : Nat) : Int), ← Int.mul_assoc]
  have hd_ne : ((a.den * b.den : Nat) : Int) ≠ 0 :=
    Int.ne_of_gt (Int.ofNat_lt.mpr (Nat.mul_pos a.den_pos b.den_pos))
  exact Int.eq_of_mul_eq_mul_right hd_ne hmul

theorem zero_mul_q (a : Q) : Q.mul Q.zero a = Q.zero := CoreRing.zero_mul a

theorem mul_nonneg {a b : Q} (ha : le Q.zero a) (hb : le Q.zero b) : le Q.zero (Q.mul a b) := by
  have h := mul_le_mul_of_nonneg (le_refl Q.zero) (le_refl Q.zero) ha hb
  rw [zero_mul_q] at h
  exact h

theorem nonneg_npow {a : Q} (ha : le Q.zero a) (n : Nat) : le Q.zero (CoreRing.npow a n) := by
  induction n with
  | zero => show le Q.zero Q.one; unfold le; decide
  | succ j ih =>
    show le Q.zero (Q.mul a (CoreRing.npow a j))
    exact mul_nonneg ha ih

theorem npow_le_npow {a b : Q} (ha : le Q.zero a) (hab : le a b) (n : Nat) :
    le (CoreRing.npow a n) (CoreRing.npow b n) := by
  induction n with
  | zero => exact le_refl Q.one
  | succ j ih =>
    show le (Q.mul a (CoreRing.npow a j)) (Q.mul b (CoreRing.npow b j))
    exact mul_le_mul_of_nonneg ha (nonneg_npow ha j) hab ih

theorem abs_npow (a : Q) (n : Nat) : abs (CoreRing.npow a n) = CoreRing.npow (abs a) n := by
  induction n with
  | zero => apply Q.ext <;> rfl
  | succ j ih =>
    show abs (Q.mul a (CoreRing.npow a j)) = Q.mul (abs a) (CoreRing.npow (abs a) j)
    rw [abs_mul, ih]

theorem npow_mul_distrib (a b : Q) (n : Nat) :
    CoreRing.npow (Q.mul a b) n = Q.mul (CoreRing.npow a n) (CoreRing.npow b n) := by
  induction n with
  | zero =>
    show Q.one = Q.mul Q.one Q.one
    rw [Q.one_mul]
  | succ j ih =>
    show Q.mul (Q.mul a b) (CoreRing.npow (Q.mul a b) j) =
         Q.mul (Q.mul a (CoreRing.npow a j)) (Q.mul b (CoreRing.npow b j))
    rw [ih, Q.mul_assoc a b, ← Q.mul_assoc b (CoreRing.npow a j),
        Q.mul_comm b (CoreRing.npow a j), Q.mul_assoc (CoreRing.npow a j),
        ← Q.mul_assoc a]

theorem le_two_pow (n : Nat) : le (Q.ofNat (n + 1)) (CoreRing.npow (Q.ofNat 2) n) := by
  have hnat : ∀ k : Nat, CoreRing.npow (Q.ofNat 2) k = Q.ofNat (2 ^ k) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      show Q.mul (Q.ofNat 2) (CoreRing.npow (Q.ofNat 2) j) = Q.ofNat (2 ^ (j + 1))
      rw [ih]
      apply Q.eq_iff.mpr
      show (Q.mk' (2 * (2 ^ j : Nat)) (1 * 1) (by decide)).num * 1 =
           ((2 ^ (j + 1) : Nat) : Int) * (Q.mk' (2 * (2 ^ j : Nat)) (1 * 1) (by decide)).den
      have hmk := Q.mk'_num_den (2 * (2 ^ j : Nat)) (1 * 1) (by decide)
      have hpow : (2 : Int) * ((2 ^ j : Nat) : Int) = ((2 ^ (j + 1) : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
      rw [hpow] at hmk
      have hmul : Q.mk' (2 * (2 ^ j : Nat)) (1 * 1) (by decide) = Q.mk' ((2 ^ (j + 1) : Nat) : Int) (1 * 1) (by decide) := by
        rw [hpow]
      rw [hmul]
      exact hmk
  rw [hnat n]
  unfold le
  show ((n + 1 : Nat) : Int) * 1 ≤ ((2 ^ n : Nat) : Int) * 1
  rw [Int.mul_one, Int.mul_one]
  apply Int.ofNat_le.mpr
  induction n with
  | zero => exact Nat.le_refl 1
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    exact Nat.add_le_add ih hpos

end Q

-- ============================================================================
-- Section 2: ConvFPS (Power Series with Positive Rational Radius of Convergence)
-- ============================================================================

/-- A formal power series `f : FPS` has a rational radius bound if there exist
    rational constants `M ≥ 0, R ≥ 0` with `|f(n)| ≤ M · R^n` for all `n`. -/
def HasRatRadius (f : FPS) : Prop :=
  ∃ (M R : Q), Q.le Q.zero M ∧ Q.le Q.zero R ∧
    ∀ n : Nat, Q.le (Q.abs (f n)) (Q.mul M (CoreRing.npow R n))

/-- The subtype of formal power series with a positive rational radius of convergence. -/
abbrev ConvFPS := { f : FPS // HasRatRadius f }

namespace ConvFPS

theorem ext {f g : ConvFPS} (h : f.val = g.val) : f = g := Subtype.ext h

/-- The zero power series is convergent (`M = 0, R = 0`). -/
def zero : ConvFPS :=
  ⟨FPS.zero, Q.zero, Q.zero, Q.le_refl Q.zero, Q.le_refl Q.zero, fun n => by
    show Q.le (Q.abs Q.zero) (Q.mul Q.zero (CoreRing.npow Q.zero n))
    rw [Q.abs_zero, Q.zero_mul_q]
    exact Q.le_refl Q.zero⟩

/-- Sum of two convergent power series is convergent (`M = M₁ + M₂, R = max R₁ R₂`). -/
def add (f g : ConvFPS) : ConvFPS :=
  ⟨FPS.add f.val g.val, by
    obtain ⟨M₁, R₁, hM₁, hR₁, hf⟩ := f.property
    obtain ⟨M₂, R₂, hM₂, hR₂, hg⟩ := g.property
    refine ⟨Q.add M₁ M₂, Q.max R₁ R₂, ?_, ?_, fun n => ?_⟩
    · have h := Q.add_le_add hM₁ hM₂
      rw [Q.zero_add] at h; exact h
    · exact Q.le_trans hR₁ (Q.le_max_left R₁ R₂)
    · have h1 := Q.le_trans (hf n)
        (Q.mul_le_mul_of_nonneg hM₁ (Q.nonneg_npow hR₁ n) (Q.le_refl M₁)
          (Q.npow_le_npow hR₁ (Q.le_max_left R₁ R₂) n))
      have h2 := Q.le_trans (hg n)
        (Q.mul_le_mul_of_nonneg hM₂ (Q.nonneg_npow hR₂ n) (Q.le_refl M₂)
          (Q.npow_le_npow hR₂ (Q.le_max_right R₁ R₂) n))
      have h3 := Q.le_trans (Q.abs_add_le (f.val n) (g.val n)) (Q.add_le_add h1 h2)
      rw [← Q.right_distrib] at h3
      exact h3⟩

/-- Scalar multiple of a convergent power series is convergent (`M = |a|·M₁, R = R₁`). -/
def smul (a : Q) (f : ConvFPS) : ConvFPS :=
  ⟨FPS.smul a f.val, by
    obtain ⟨M, R, hM, hR, hf⟩ := f.property
    refine ⟨Q.mul (Q.abs a) M, R, ?_, hR, fun n => ?_⟩
    · exact Q.mul_nonneg (Q.abs_nonneg a) hM
    · show Q.le (Q.abs (Q.mul a (f.val n))) (Q.mul (Q.mul (Q.abs a) M) (CoreRing.npow R n))
      rw [Q.abs_mul, Q.mul_assoc]
      exact Q.mul_le_mul_of_nonneg (Q.abs_nonneg a) (Q.abs_nonneg (f.val n)) (Q.le_refl _) (hf n)⟩

/-- Formal derivative `D` preserves rational radius bounds (`M' = M·R, R' = 2·R`). -/
def diff (f : ConvFPS) : ConvFPS :=
  ⟨FPS.deriv f.val, by
    obtain ⟨M, R, hM, hR, hf⟩ := f.property
    refine ⟨Q.mul M R, Q.mul (Q.ofNat 2) R, ?_, ?_, fun n => ?_⟩
    · exact Q.mul_nonneg hM hR
    · exact Q.mul_nonneg (show Q.le Q.zero (Q.ofNat 2) by unfold Q.le; decide) hR
    · show Q.le (Q.abs (Q.mul (Q.ofNat (n + 1)) (f.val (n + 1))))
                (Q.mul (Q.mul M R) (CoreRing.npow (Q.mul (Q.ofNat 2) R) n))
      rw [Q.abs_mul, Q.npow_mul_distrib]
      have habs_nat : Q.abs (Q.ofNat (n + 1)) = Q.ofNat (n + 1) := by
        apply Q.ext <;> rfl
      rw [habs_nat]
      have h1 : Q.le (Q.mul (Q.ofNat (n + 1)) (Q.abs (f.val (n + 1))))
                     (Q.mul (CoreRing.npow (Q.ofNat 2) n) (Q.mul M (CoreRing.npow R (n + 1)))) :=
        Q.mul_le_mul_of_nonneg
          (show Q.le Q.zero (Q.ofNat (n + 1)) by rw [Q.le_zero_iff]; exact Int.natCast_nonneg (n + 1))
          (Q.abs_nonneg _)
          (Q.le_two_pow n) (hf (n + 1))
      have hrearr : Q.mul (CoreRing.npow (Q.ofNat 2) n) (Q.mul M (Q.mul R (CoreRing.npow R n))) =
                    Q.mul (Q.mul M R) (Q.mul (CoreRing.npow (Q.ofNat 2) n) (CoreRing.npow R n)) := by
        rw [← Q.mul_assoc M R, Q.mul_comm (CoreRing.npow (Q.ofNat 2) n),
            Q.mul_assoc (Q.mul M R), Q.mul_comm (CoreRing.npow R n)]
      change Q.le (Q.mul (Q.ofNat (n + 1)) (Q.abs (f.val (n + 1))))
                  (Q.mul (Q.mul M R) (Q.mul (CoreRing.npow (Q.ofNat 2) n) (CoreRing.npow R n)))
      rw [← hrearr]
      exact h1⟩

/-- Dilation `S_c : x ↦ c · x` preserves rational radius bounds (`M' = M, R' = |c|·R`). -/
def dil (c : Q) (f : ConvFPS) : ConvFPS :=
  ⟨FPS.dilate c f.val, by
    obtain ⟨M, R, hM, hR, hf⟩ := f.property
    refine ⟨M, Q.mul (Q.abs c) R, hM, ?_, fun n => ?_⟩
    · exact Q.mul_nonneg (Q.abs_nonneg c) hR
    · show Q.le (Q.abs (Q.mul (CoreRing.npow c n) (f.val n)))
                (Q.mul M (CoreRing.npow (Q.mul (Q.abs c) R) n))
      rw [Q.abs_mul, Q.abs_npow, Q.npow_mul_distrib]
      have h1 := Q.mul_le_mul_of_nonneg (Q.nonneg_npow (Q.abs_nonneg c) n) (Q.abs_nonneg _)
        (Q.le_refl _) (hf n)
      have hrearr : Q.mul (CoreRing.npow (Q.abs c) n) (Q.mul M (CoreRing.npow R n)) =
                    Q.mul M (Q.mul (CoreRing.npow (Q.abs c) n) (CoreRing.npow R n)) := by
        rw [← Q.mul_assoc, Q.mul_comm (CoreRing.npow (Q.abs c) n) M, Q.mul_assoc]
      rw [← hrearr]
      exact h1⟩

/-- Concrete `CoreDDModuleCtx` for `Q⟨D, S_{c₁}, …, S_{c_k}⟩` acting on `ConvFPS`. -/
def constDilConvModule {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CoreDDModuleCtx (constDilCtx cs hcs) ConvFPS where
  mzero := ConvFPS.zero
  madd := ConvFPS.add
  smul := ConvFPS.smul
  D := ConvFPS.diff
  S := fun r => ConvFPS.dil (cs r)
  madd_assoc := fun x y z => ConvFPS.ext ((constDilFpsModule cs hcs).madd_assoc x.val y.val z.val)
  mzero_add := fun x => ConvFPS.ext ((constDilFpsModule cs hcs).mzero_add x.val)
  madd_zero := fun x => ConvFPS.ext ((constDilFpsModule cs hcs).madd_zero x.val)
  madd_comm := fun x y => ConvFPS.ext ((constDilFpsModule cs hcs).madd_comm x.val y.val)
  smul_zero := fun a => ConvFPS.ext ((constDilFpsModule cs hcs).smul_zero a)
  zero_smul := fun x => ConvFPS.ext ((constDilFpsModule cs hcs).zero_smul x.val)
  one_smul := fun x => ConvFPS.ext ((constDilFpsModule cs hcs).one_smul x.val)
  smul_add := fun a x y => ConvFPS.ext ((constDilFpsModule cs hcs).smul_add a x.val y.val)
  add_smul := fun a b x => ConvFPS.ext ((constDilFpsModule cs hcs).add_smul a b x.val)
  mul_smul := fun a b x => ConvFPS.ext ((constDilFpsModule cs hcs).mul_smul a b x.val)
  D_zero := ConvFPS.ext (constDilFpsModule cs hcs).D_zero
  D_add := fun x y => ConvFPS.ext ((constDilFpsModule cs hcs).D_add x.val y.val)
  D_smul := fun a x => ConvFPS.ext ((constDilFpsModule cs hcs).D_smul a x.val)
  S_zero := fun r => ConvFPS.ext ((constDilFpsModule cs hcs).S_zero r)
  S_add := fun r x y => ConvFPS.ext ((constDilFpsModule cs hcs).S_add r x.val y.val)
  S_smul := fun r a x => ConvFPS.ext ((constDilFpsModule cs hcs).S_smul r a x.val)
  S_D := fun r x => ConvFPS.ext ((constDilFpsModule cs hcs).S_D r x.val)
  S_comm := fun r s x => ConvFPS.ext ((constDilFpsModule cs hcs).S_comm r s x.val)

/-- Concrete `CorePushforward.OreAction` of `Q⟨D, S_{c₁}, …, S_{c_k}⟩` on `ConvFPS`. -/
def multiConstDilConvAction {k : Nat} (cs : Fin k → Q) (hcs : ∀ r : Fin k, cs r ≠ Q.zero) :
    CorePushforward.OreAction (multiConstDilLeftOre cs hcs) ConvFPS :=
  (constDilConvModule cs hcs).toOreAction

-- ============================================================================
-- Section 3: Concrete Convergent Witnesses (expFPS and Geometric Series)
-- ============================================================================

/-- `expFPS = ∑ x^n / n!` belongs to `ConvFPS` with explicit bound `M = 1, R = 1`. -/
def expConvFPS : ConvFPS :=
  ⟨FPS.expFPS, Q.one, Q.one,
    show Q.le Q.zero Q.one by unfold Q.le; decide,
    show Q.le Q.zero Q.one by unfold Q.le; decide,
    fun n => by
      have h1pow : CoreRing.npow Q.one n = Q.one := by
        induction n with
        | zero => rfl
        | succ j ih => show Q.mul Q.one (CoreRing.npow Q.one j) = Q.one; rw [ih, Q.one_mul]
      rw [h1pow, Q.one_mul]
      show Q.le (Q.abs (Q.mk' 1 (FPS.fact n) (FPS.fact_pos n))) Q.one
      have habs : Q.abs (Q.mk' 1 (FPS.fact n) (FPS.fact_pos n)) = Q.mk' 1 (FPS.fact n) (FPS.fact_pos n) := by
        apply Q.eq_iff.mpr
        have hmk := Q.mk'_num_den 1 (FPS.fact n) (FPS.fact_pos n)
        let q := Q.mk' 1 (FPS.fact n) (FPS.fact_pos n)
        have hnn : (0 : Int) ≤ q.num := by
          have hpos : (0 : Int) < (FPS.fact n : Int) := Int.ofNat_lt.mpr (FPS.fact_pos n)
          have hqpos : (0 : Int) ≤ (q.den : Int) := Int.le_of_lt (Q.den_pos_int q)
          have hmul : (0 : Int) ≤ q.num * (FPS.fact n : Int) := by
            rw [hmk]; exact Int.mul_nonneg (by decide) hqpos
          exact Int.le_of_mul_le_mul_right (by rw [Int.zero_mul]; exact hmul) hpos
        have heq : (q.num.natAbs : Int) = q.num := Int.natAbs_of_nonneg hnn
        show (q.num.natAbs : Int) * (q.den : Int) = q.num * (q.den : Int)
        rw [heq]
      rw [habs, Q.mk'_le_iff]
      show (1 : Int) * 1 ≤ 1 * (FPS.fact n : Int)
      rw [Int.one_mul, Int.one_mul]
      exact Int.ofNat_le.mpr (FPS.fact_pos n)⟩

/-- Geometric series `∑ a^n x^n` belongs to `ConvFPS` with `M = 1, R = |a|`. -/
def geomConvFPS (a : Q) : ConvFPS :=
  ⟨fun n => CoreRing.npow a n, Q.one, Q.abs a,
    show Q.le Q.zero Q.one by unfold Q.le; decide,
    Q.abs_nonneg a,
    fun n => by
      rw [Q.abs_npow, Q.one_mul]
      exact Q.le_refl _⟩

theorem expConvFPS_ne_zero : expConvFPS ≠ ConvFPS.zero := by
  intro h
  have h0 : expConvFPS.val 0 = ConvFPS.zero.val 0 := congrArg (fun x => x.val 0) h
  exact (by decide : Q.one ≠ Q.zero) h0

/-- All-words pushforward on `ConvFPS` for the coupled seed `A3_weierstrass_ps_analog`
    in `Q⟨D, S_{1/2}⟩`. -/
theorem A3_convFPS_all_words_hom
    (f g : ConvFPS)
    (hf : (multiConstDilConvAction CoupledSeeds.scalesA3 CoupledSeeds.scalesA3_ne).eval CoupledSeeds.L_A3 f = ConvFPS.zero)
    (w : List (CorePushforward.Step (multiConstDilLeftOre CoupledSeeds.scalesA3 CoupledSeeds.scalesA3_ne)))
    (hw : CorePushforward.WordRel (multiConstDilConvAction CoupledSeeds.scalesA3 CoupledSeeds.scalesA3_ne) w f g) :
    ∃ L' : CoupledSeeds.A3Alg, L' ≠ (multiConstDilLeftOre CoupledSeeds.scalesA3 CoupledSeeds.scalesA3_ne).zero ∧
      (multiConstDilConvAction CoupledSeeds.scalesA3 CoupledSeeds.scalesA3_ne).eval L' g = ConvFPS.zero :=
  CorePushforward.pushforward_word_hom
    (multiConstDilConvAction CoupledSeeds.scalesA3 CoupledSeeds.scalesA3_ne) ConvFPS.zero
    (fun P => (constDilConvModule CoupledSeeds.scalesA3 CoupledSeeds.scalesA3_ne).toOreAction_eval_zero P)
    CoupledSeeds.L_A3_ne_zero hf hw

end ConvFPS

end CoreConcrete
