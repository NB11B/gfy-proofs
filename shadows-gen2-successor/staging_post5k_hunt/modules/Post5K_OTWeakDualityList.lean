import DTBRCore
namespace Post5K_OTWeakDualityList
open DTBRCore

-- Entry: (dual_sum = u_i + v_j, cost = c_ij, mass = pi_ij : Nat)
def dualSum : List (Int × Int × Nat) → Int
  | [] => 0
  | (uv, _, p) :: rest => uv * (p : Int) + dualSum rest

def primalCost : List (Int × Int × Nat) → Int
  | [] => 0
  | (_, c, p) :: rest => c * (p : Int) + primalCost rest

theorem ot_weak_duality_list (plan : List (Int × Int × Nat))
    (hfeas : ∀ e ∈ plan, e.1 ≤ e.2.1) :
    dualSum plan ≤ primalCost plan := by
  induction plan with
  | nil => decide
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    have hd : uv ≤ c := hfeas (uv, c, p) (List.mem_cons_self ..)
    have hrest : ∀ e' ∈ rest, e'.1 ≤ e'.2.1 := fun e' he' => hfeas e' (List.mem_cons_of_mem _ he')
    have hm : uv * (p : Int) ≤ c * (p : Int) := Int.mul_le_mul_of_nonneg_right hd (Int.natCast_nonneg p)
    have hih := ih hrest
    simp only [dualSum, primalCost]; omega

theorem ot_comp_slack_eq (plan : List (Int × Int × Nat))
    (hslack : ∀ e ∈ plan, e.2.2 = 0 ∨ e.1 = e.2.1) :
    dualSum plan = primalCost plan := by
  induction plan with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    have hs := hslack (uv, c, p) (List.mem_cons_self ..)
    have hrest : ∀ e' ∈ rest, e'.2.2 = 0 ∨ e'.1 = e'.2.1 :=
      fun e' he' => hslack e' (List.mem_cons_of_mem _ he')
    simp only [dualSum, primalCost, ih hrest]
    dsimp only at hs
    cases hs with
    | inl hz => rw [hz]; simp
    | inr heq => rw [heq]

theorem ot_dual_append (a b : List (Int × Int × Nat)) :
    dualSum (a ++ b) = dualSum a + dualSum b := by
  induction a with
  | nil => simp [dualSum]
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    simp only [List.cons_append, dualSum, ih]; omega

theorem ot_primal_append (a b : List (Int × Int × Nat)) :
    primalCost (a ++ b) = primalCost a + primalCost b := by
  induction a with
  | nil => simp [primalCost]
  | cons e rest ih =>
    rcases e with ⟨uv, c, p⟩
    simp only [List.cons_append, primalCost, ih]; omega

end Post5K_OTWeakDualityList
