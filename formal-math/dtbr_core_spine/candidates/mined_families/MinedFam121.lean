import DTBRCore
namespace MinedFam121
open DTBRCore

def dFwd (f : Nat → Int) (n : Nat) : Int := f (n + 1) - f n
def sumF (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumF f n + f n

theorem sbp_step (u v : Nat → Int) (n : Nat) :
    u n * dFwd v n + v (n + 1) * dFwd u n = u (n + 1) * v (n + 1) - u n * v n := by
  unfold dFwd; grind

theorem summation_by_parts (u v : Nat → Int) (n : Nat) :
    sumF (fun k => u k * dFwd v k) n + sumF (fun k => v (k + 1) * dFwd u k) n =
    u n * v n - u 0 * v 0 := by
  induction n with
  | zero => simp [sumF]
  | succ m ih =>
    simp only [sumF]
    have hs := sbp_step u v m
    omega

theorem sumF_zero (f : Nat → Int) : sumF f 0 = 0 := rfl
theorem sumF_add (f g : Nat → Int) (n : Nat) :
    sumF (fun k => f k + g k) n = sumF f n + sumF g n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumF, ih]; omega
theorem sumF_const (c : Int) (n : Nat) : sumF (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [sumF]
  | succ m ih => simp [sumF, ih]; grind
theorem sbp_const_u (c : Int) (v : Nat → Int) (n : Nat) :
    sumF (fun k => c * dFwd v k) n = c * (v n - v 0) := by
  have h := summation_by_parts (fun _ => c) v n
  have hz : ∀ m : Nat, sumF (fun k => v (k + 1) * dFwd (fun _ => c) k) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ j ih => simp only [sumF, dFwd, Int.sub_self, Int.mul_zero, Int.add_zero] at ih ⊢; exact ih
  rw [hz n] at h; grind
theorem sbp_witness_id : sumF (fun k => (k : Int) * 1) 4 + sumF (fun k => ((k + 1 : Nat) : Int) * 1) 4 = 16 := by decide
theorem sbp_shift_fails : (1 : Int) * 1 ≠ 1 * 2 := by decide
theorem dFwd_zero_const (c : Int) (n : Nat) : dFwd (fun _ => c) n = 0 := by unfold dFwd; dsimp only; omega

def sbpStratum : VerifiedStratum where
  name := "SumByPartsNonneg"
  α := Nat
  op := fun n => n + 1
  inv := fun n => 0 ≤ sumF (fun k => (k : Int)) n ∧ 1 ≤ n
  preserves := fun n hn => by
    have : 0 ≤ sumF (fun k => (k : Int)) (n + 1) := by
      simp only [sumF]; omega
    exact ⟨this, by omega⟩
  negWitness := 0
  negBreaks := by decide

end MinedFam121
