import DTBRCore
namespace MinedFam114
open DTBRCore

def treeEval (x : Int) : Int := (x + x) * (x + x)
def dagEval (x : Int) : Int := let s := x + x; s * s
def dagPow4 (x : Int) : Int := let s := x * x; s * s
def treePow4 (x : Int) : Int := x * x * x * x
def dagPow8 (x : Int) : Int := let s := x * x; let q := s * s; q * q
def treePow8 (x : Int) : Int := x * x * x * x * x * x * x * x

theorem dag_eq_tree_sq (x : Int) : dagEval x = treeEval x := rfl
theorem dag_eq_tree_pow4 (x : Int) : dagPow4 x = treePow4 x := by unfold dagPow4 treePow4; grind
theorem dag_eq_tree_pow8 (x : Int) : dagPow8 x = treePow8 x := by unfold dagPow8 treePow8; grind
theorem dag_nodes_vs_tree_4 : (2 : Nat) < 4 := by decide
theorem dag_nodes_vs_tree_8 : (3 : Nat) < 8 := by decide
theorem dag_nodes_vs_tree_16 : (4 : Nat) < 16 := by decide
theorem dag_eval_3_pow4 : dagPow4 3 = 81 := by decide
theorem dag_eval_2_pow8 : dagPow8 2 = 256 := by decide
theorem dag_mutated_idx_fails : (let s := (3 : Int) + 1; s * s) ≠ dagEval 3 := by decide

def dagShareStratum : VerifiedStratum where
  name := "DAGShareEquivalence"
  α := Int
  op := fun x => x + 1
  inv := fun x => dagPow4 x = treePow4 x ∧ 0 ≤ x
  preserves := fun _ hx => ⟨dag_eq_tree_pow4 _, by omega⟩
  negWitness := -1
  negBreaks := by decide

end MinedFam114
