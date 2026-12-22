import DTBRCore

/-!
# AdapterCategoryDFA — Category Laws for `DTBRCore.Comp` & Even-Ones DFA (Pillar 6)
-/

namespace AdapterCategoryDFA

open DTBRCore

-- Small endomorphism category laws on DTBRCore.DTBR4
theorem comp_id_left (f : DTBR4 → DTBR4) : Comp id f = f := rfl
theorem comp_id_right (f : DTBR4 → DTBR4) : Comp f id = f := rfl
theorem comp_assoc (h g f : DTBR4 → DTBR4) : Comp (Comp h g) f = Comp h (Comp g f) := rfl

-- Functor laws for foldOps over operator lists
theorem foldOps_nil {α : Type} (x : α) : foldOps [] x = x := rfl

theorem foldOps_append {α : Type} (xs ys : List (α → α)) (x : α) :
    foldOps (xs ++ ys) x = foldOps ys (foldOps xs x) := by
  simp only [foldOps, List.foldl_append]

-- Even-ones parity DFA over List Bool
def dfaStep (q : Bool) (b : Bool) : Bool := q != b
def dfaRun (q : Bool) (w : List Bool) : Bool := w.foldl dfaStep q
def dfaAccepts (w : List Bool) : Bool := dfaRun false w == false

theorem dfa_append_state (q : Bool) (u v : List Bool) :
    dfaRun q (u ++ v) = dfaRun (dfaRun q u) v := by
  simp only [dfaRun, List.foldl_append]

theorem dfa_accepts_empty : dfaAccepts [] = true := by decide
theorem dfa_accepts_11 : dfaAccepts [true, true] = true := by decide
theorem dfa_rejects_single_true : dfaAccepts [true] = false := by decide

def dfaStratum : VerifiedStratum where
  name := "even_ones_parity_dfa"
  α := List Bool
  op := fun w => true :: true :: w
  inv := fun w => dfaAccepts w = true
  preserves := fun w hw => by
    have hrun : dfaRun false (true :: true :: w) = dfaRun false w := by
      simp [dfaRun, dfaStep]
    unfold dfaAccepts at hw ⊢
    rw [hrun]
    exact hw
  negWitness := [true]
  negBreaks := by decide

end AdapterCategoryDFA
