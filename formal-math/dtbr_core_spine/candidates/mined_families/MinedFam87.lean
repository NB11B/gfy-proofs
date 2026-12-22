import DTBRCore
namespace MinedFam87
open DTBRCore

def absI (a : Int) : Int := if 0 ≤ a then a else -a
def l1 (x y : DTBR4) : Int :=
  absI (x.w0 - y.w0) + absI (x.w1 - y.w1) + absI (x.w2 - y.w2) + absI (x.w3 - y.w3)

private theorem absI_nn (a : Int) : 0 ≤ absI a := by unfold absI; split <;> omega
private theorem absI_symm_sub (a b : Int) : absI (a - b) = absI (b - a) := by
  unfold absI; split <;> split <;> omega
private theorem absI_tri_sub (a b c : Int) : absI (a - c) ≤ absI (a - b) + absI (b - c) := by
  unfold absI; split <;> split <;> split <;> omega
private theorem absI_eq_zero_sub (a b : Int) : absI (a - b) = 0 → a = b := by
  unfold absI; split <;> omega

theorem l1_nonneg (x y : DTBR4) : 0 ≤ l1 x y := by
  unfold l1
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (absI_nn _) (absI_nn _)) (absI_nn _)) (absI_nn _)

theorem l1_self (x : DTBR4) : l1 x x = 0 := by
  cases x; unfold l1 absI; grind

theorem l1_symm (x y : DTBR4) : l1 x y = l1 y x := by
  cases x with | mk x0 x1 x2 x3 =>
    cases y with | mk y0 y1 y2 y3 =>
      unfold l1; dsimp only
      rw [absI_symm_sub x0 y0, absI_symm_sub x1 y1, absI_symm_sub x2 y2, absI_symm_sub x3 y3]

theorem l1_eq_zero_iff (x y : DTBR4) : l1 x y = 0 ↔ x = y := by
  cases x with | mk x0 x1 x2 x3 =>
    cases y with | mk y0 y1 y2 y3 =>
      unfold l1; dsimp only
      constructor
      · intro h
        have n0 := absI_nn (x0 - y0)
        have n1 := absI_nn (x1 - y1)
        have n2 := absI_nn (x2 - y2)
        have n3 := absI_nn (x3 - y3)
        simp only [DTBR4.mk.injEq]
        exact ⟨absI_eq_zero_sub x0 y0 (by omega),
               absI_eq_zero_sub x1 y1 (by omega),
               absI_eq_zero_sub x2 y2 (by omega),
               absI_eq_zero_sub x3 y3 (by omega)⟩
      · intro h
        simp only [DTBR4.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        unfold absI; simp

theorem l1_triangle (x y z : DTBR4) : l1 x z ≤ l1 x y + l1 y z := by
  cases x with | mk x0 x1 x2 x3 =>
    cases y with | mk y0 y1 y2 y3 =>
      cases z with | mk z0 z1 z2 z3 =>
        unfold l1; dsimp only
        have t0 := absI_tri_sub x0 y0 z0
        have t1 := absI_tri_sub x1 y1 z1
        have t2 := absI_tri_sub x2 y2 z2
        have t3 := absI_tri_sub x3 y3 z3
        omega

theorem l1_unit_basis : l1 ⟨1, 0, 0, 0⟩ ⟨0, 1, 0, 0⟩ = 2 := by decide
theorem l1_antipodal : l1 ⟨1, 1, 1, 1⟩ ⟨-1, -1, -1, -1⟩ = 8 := by decide
theorem l1_shift_inv (s x y : DTBR4) :
    l1 ⟨x.w0 + s.w0, x.w1 + s.w1, x.w2 + s.w2, x.w3 + s.w3⟩
       ⟨y.w0 + s.w0, y.w1 + s.w1, y.w2 + s.w2, y.w3 + s.w3⟩ = l1 x y := by
  cases x; cases y; cases s; unfold l1; dsimp only
  simp only [show ∀ a b c : Int, (a + c) - (b + c) = a - b from fun _ _ _ => by omega]

theorem l1_pos_of_ne (x y : DTBR4) (h : x ≠ y) : 0 < l1 x y := by
  have hnn := l1_nonneg x y
  have hne : l1 x y ≠ 0 := fun hz => h ((l1_eq_zero_iff x y).mp hz)
  omega

def manhattanStratum : VerifiedStratum where
  name := "ManhattanDTBR4Nonneg"
  α := DTBR4
  op := fun x => ⟨x.w1, x.w0, x.w2, x.w3⟩
  inv := fun x => l1 x ⟨0, 0, 0, 0⟩ = 4
  preserves := fun x hx => by
    cases x; unfold l1 at hx ⊢; dsimp only at hx ⊢; omega
  negWitness := ⟨1, 0, 0, 0⟩
  negBreaks := by decide

end MinedFam87
