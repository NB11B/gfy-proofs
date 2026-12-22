import DTBRCore
namespace MinedFam13Quaternions
open DTBRCore
def qNorm (q : DTBR4) : Int := q.w0*q.w0 + q.w1*q.w1 + q.w2*q.w2 + q.w3*q.w3
def qMul (p q : DTBR4) : DTBR4 :=
  ⟨p.w0*q.w0 - p.w1*q.w1 - p.w2*q.w2 - p.w3*q.w3,
   p.w0*q.w1 + p.w1*q.w0 + p.w2*q.w3 - p.w3*q.w2,
   p.w0*q.w2 - p.w1*q.w3 + p.w2*q.w0 + p.w3*q.w1,
   p.w0*q.w3 + p.w1*q.w2 - p.w2*q.w1 + p.w3*q.w0⟩
def qConj (q : DTBR4) : DTBR4 := ⟨q.w0, -q.w1, -q.w2, -q.w3⟩
def qMonoid : MonoidInvariant where
  α := DTBR4
  mul := qMul
  one := ⟨1,0,0,0⟩
  norm := qNorm
  norm_one := by decide
  norm_mul := fun p q => by unfold qNorm qMul; grind
def qi : DTBR4 := ⟨0,1,0,0⟩
def qj : DTBR4 := ⟨0,0,1,0⟩
def qk : DTBR4 := ⟨0,0,0,1⟩
def qone : DTBR4 := ⟨1,0,0,0⟩
def qneg : DTBR4 := ⟨-1,0,0,0⟩

theorem q_01_euler_4sq : ∀ p q : DTBR4, qNorm (qMul p q) = qNorm p * qNorm q := qMonoid.norm_mul
theorem q_02_mul_assoc : ∀ a b c : DTBR4, qMul (qMul a b) c = qMul a (qMul b c) := by intro a b c; cases a; cases b; cases c; simp only [qMul]; congr 1 <;> grind
theorem q_03_i_sq : qMul qi qi = qneg := by decide
theorem q_04_j_sq : qMul qj qj = qneg := by decide
theorem q_05_k_sq : qMul qk qk = qneg := by decide
theorem q_06_ij_eq_k : qMul qi qj = qk := by decide
theorem q_07_jk_eq_i : qMul qj qk = qi := by decide
theorem q_08_ki_eq_j : qMul qk qi = qj := by decide
theorem q_09_ji_eq_neg_k : qMul qj qi = ⟨0,0,0,-1⟩ := by decide
theorem q_10_non_comm : qMul qi qj ≠ qMul qj qi := by decide
theorem q_11_ijk_neg_one : qMul (qMul qi qj) qk = qneg := by decide
theorem q_12_conj_invol : ∀ q : DTBR4, qConj (qConj q) = q := by intro ⟨a,b,c,d⟩; simp [qConj]
theorem q_13_conj_norm : ∀ q : DTBR4, qNorm (qConj q) = qNorm q := by intro q; unfold qNorm qConj; grind
theorem q_14_unit_i_iter : ∀ x : DTBR4, ∀ k : Nat, qNorm (Iter (qMul qi) k x) = qNorm x := fun x k => MonoidInvariant.iter_unit_preserves_norm qMonoid qi x (by decide) k
theorem q_15_unit_j_iter : ∀ x : DTBR4, ∀ k : Nat, qNorm (Iter (qMul qj) k x) = qNorm x := fun x k => MonoidInvariant.iter_unit_preserves_norm qMonoid qj x (by decide) k
theorem q_16_k_iter_norm : ∀ x : DTBR4, ∀ k : Nat, qNorm (Iter (qMul qk) k x) = qNorm x := fun x k => MonoidInvariant.iter_unit_preserves_norm qMonoid qk x (by decide) k
theorem q_17_i_ord4 : Iter (qMul qi) 4 qone = qone := by decide
theorem q_18_j_ord4 : Iter (qMul qj) 4 qone = qone := by decide
theorem q_19_k_ord4 : Iter (qMul qk) 4 qone = qone := by decide
theorem q_20_i_ord8 : Iter (qMul qi) 8 qone = qone := by decide
theorem q_21_j_ord8 : Iter (qMul qj) 8 qone = qone := by decide
theorem q_22_k_ord8 : Iter (qMul qk) 8 qone = qone := by decide
theorem q_23_kj_neg_i : qMul qk qj = ⟨0,-1,0,0⟩ := by decide
theorem q_24_ik_neg_j : qMul qi qk = ⟨0,0,-1,0⟩ := by decide
theorem q_25_norm_345 : qNorm ⟨0,3,4,0⟩ = 25 := by decide
end MinedFam13Quaternions
