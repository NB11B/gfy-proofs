import DTBRCore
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
