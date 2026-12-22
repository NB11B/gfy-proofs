import DTBRCore
namespace MinedFam53QuaternionUniversal
open DTBRCore

def qOne : DTBR4 := ⟨1, 0, 0, 0⟩
def qAdd (p q : DTBR4) : DTBR4 := ⟨p.w0 + q.w0, p.w1 + q.w1, p.w2 + q.w2, p.w3 + q.w3⟩
def qConj (p : DTBR4) : DTBR4 := ⟨p.w0, -p.w1, -p.w2, -p.w3⟩
def qMul (p q : DTBR4) : DTBR4 :=
  ⟨p.w0 * q.w0 - p.w1 * q.w1 - p.w2 * q.w2 - p.w3 * q.w3,
   p.w0 * q.w1 + p.w1 * q.w0 + p.w2 * q.w3 - p.w3 * q.w2,
   p.w0 * q.w2 - p.w1 * q.w3 + p.w2 * q.w0 + p.w3 * q.w1,
   p.w0 * q.w3 + p.w1 * q.w2 - p.w2 * q.w1 + p.w3 * q.w0⟩
def qNorm (p : DTBR4) : Int := p.w0 * p.w0 + p.w1 * p.w1 + p.w2 * p.w2 + p.w3 * p.w3

theorem q_mul_one (p : DTBR4) : qMul p qOne = p := by
  cases p; unfold qMul qOne; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem q_one_mul (p : DTBR4) : qMul qOne p = p := by
  cases p; unfold qMul qOne; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem q_mul_assoc (p q r : DTBR4) : qMul (qMul p q) r = qMul p (qMul q r) := by
  cases p; cases q; cases r; unfold qMul; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem q_add_comm (p q : DTBR4) : qAdd p q = qAdd q p := by
  cases p; cases q; unfold qAdd; simp only [DTBR4.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem q_add_assoc (p q r : DTBR4) : qAdd (qAdd p q) r = qAdd p (qAdd q r) := by
  cases p; cases q; cases r; unfold qAdd; simp only [DTBR4.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem q_conj_invol (p : DTBR4) : qConj (qConj p) = p := by
  cases p; unfold qConj; simp only [DTBR4.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩

theorem q_conj_antihom (p q : DTBR4) : qConj (qMul p q) = qMul (qConj q) (qConj p) := by
  cases p; cases q; unfold qConj qMul; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem q_norm_conj (p : DTBR4) : qNorm (qConj p) = qNorm p := by
  cases p; unfold qNorm qConj; grind

theorem q_norm_mul (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    qNorm (qMul ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩) =
    qNorm ⟨a0, a1, a2, a3⟩ * qNorm ⟨b0, b1, b2, b3⟩ := by
  unfold qNorm qMul; grind

theorem q_mul_conj_eq_norm_scalar (p : DTBR4) : qMul p (qConj p) = ⟨qNorm p, 0, 0, 0⟩ := by
  cases p; unfold qMul qConj qNorm; simp only [DTBR4.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

end MinedFam53QuaternionUniversal
