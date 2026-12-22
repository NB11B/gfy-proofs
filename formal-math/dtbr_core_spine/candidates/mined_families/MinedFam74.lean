import DTBRCore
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
