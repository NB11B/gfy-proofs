import DTBRCore
namespace MinedFam116
open DTBRCore

def hornerE : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * hornerE cs x
def directE (cs : List Int) (x : Int) (k : Nat) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c * x ^ k + directE rest x (k + 1)

theorem directE_shift (cs : List Int) (x : Int) (k : Nat) :
    directE cs x (k + 1) = x * directE cs x k := by
  induction cs generalizing k with
  | nil => simp [directE]
  | cons c rest ih =>
    simp only [directE, ih, Int.pow_succ]
    grind

theorem horner_eq_direct (cs : List Int) (x : Int) :
    hornerE cs x = directE cs x 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [hornerE, directE, Int.pow_zero, Int.mul_one, ih, directE_shift]

theorem hd_witness_1 : hornerE [1, 2, 3] 2 = directE [1, 2, 3] 2 0 := by decide
theorem hd_witness_2 : hornerE [5, -1, 2, 1] 3 = directE [5, -1, 2, 1] 3 0 := by decide
theorem hd_witness_3 : hornerE [7] 10 = 7 := by decide
theorem hd_witness_0 : hornerE [4, 9, 1] 0 = 4 := by decide
theorem hd_rev_fails : hornerE [1, 2, 3] 2 ≠ hornerE [3, 2, 1] 2 := by decide
theorem hd_nil (x : Int) : hornerE [] x = 0 := rfl

theorem hd_eq_ref (x : Int) : hornerE [2, 3] x = directE [2, 3] x 0 := horner_eq_direct [2, 3] x

def hornerStratum : VerifiedStratum where
  name := "HornerEqDirect"
  α := Int
  op := fun x => x + 1
  inv := fun x => hornerE [1, 2, 3] x = directE [1, 2, 3] x 0 ∧ 0 ≤ x
  preserves := fun _ hx => ⟨horner_eq_direct [1, 2, 3] _, by omega⟩
  negWitness := -1
  negBreaks := by decide

end MinedFam116
