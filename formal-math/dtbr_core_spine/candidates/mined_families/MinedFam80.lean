import DTBRCore
import MinedFam53QuaternionUniversal
import MinedFam54SL2ZCayleyUniversal
import MinedFam63QuaternionStratum
import MinedFam64SL2ZStratum
import MinedFam71
import MinedFam73
import MinedFam78
namespace MinedFam80
open DTBRCore MinedFam53QuaternionUniversal MinedFam54SL2ZCayleyUniversal

theorem lift_dtbr4_to_dtbr8_norm (p : DTBR4) :
    MinedFam71.oNorm ⟨p, ⟨0, 0, 0, 0⟩⟩ = qNorm p := by
  cases p; unfold MinedFam71.oNorm qNorm; dsimp only; omega

theorem lift_dtbr4_to_dtbr8_mul (p q : DTBR4) :
    MinedFam71.oMul ⟨p, ⟨0, 0, 0, 0⟩⟩ ⟨q, ⟨0, 0, 0, 0⟩⟩ = ⟨qMul p q, ⟨0, 0, 0, 0⟩⟩ :=
  MinedFam71.o_embed_quat_mul p q

theorem lift_dtbr4_unit_preserved (u x : DTBR4) (hu : qNorm u = 1) (k : Nat) :
    qNorm (Iter (qMul u) k x) = qNorm x :=
  MinedFam63QuaternionStratum.quat_unit_iter_preserves_norm u x hu k

theorem lift_m2_to_m3_tr (m : MinedFam7LinearAlgebra.M2) :
    MinedFam73.tr3 ⟨m.a, m.b, 0, m.c, m.d, 0, 0, 0, 0⟩ = MinedFam7LinearAlgebra.tr2 m := by
  cases m; unfold MinedFam73.tr3 MinedFam7LinearAlgebra.tr2; dsimp only; omega

theorem lift_m2_to_m3_det (m : MinedFam7LinearAlgebra.M2) :
    MinedFam73.det3 ⟨m.a, m.b, 0, m.c, m.d, 0, 0, 0, 1⟩ = MinedFam7LinearAlgebra.det2 m := by
  cases m; unfold MinedFam73.det3 MinedFam7LinearAlgebra.det2; grind

theorem lift_m2_ch_zero (a b c d : Int) :
    chCheck ⟨a, b, c, d⟩ = ⟨0, 0, 0, 0⟩ :=
  MinedFam64SL2ZStratum.sl2z_ch_zero_universal a b c d

theorem lift_sl2z_disc_invariant (m : MinedFam7LinearAlgebra.M2) (q : MinedFam78.QForm)
    (h : MinedFam7LinearAlgebra.det2 m = 1) :
    MinedFam78.disc (MinedFam78.actQF m q) = MinedFam78.disc q :=
  MinedFam78.disc_sl2z_invariant m q h

theorem defeq_dtbr4_zero_embed (p : DTBR4) :
    (⟨p, ⟨0, 0, 0, 0⟩⟩ : MinedFam71.DTBR8).lo = p := rfl

theorem defeq_m2_sl2z_shear :
    MinedFam64SL2ZStratum.sl2zStratum.op = MinedFam7LinearAlgebra.mul2 ⟨1, 1, 0, 1⟩ := rfl

def spineBridgeR10Stratum : VerifiedStratum where
  name := "CrossBridgeR10DTBR4Norm"
  α := DTBR4
  op := qMul ⟨0, 0, 1, 0⟩
  inv := fun p => MinedFam71.oNorm ⟨p, ⟨0, 0, 0, 0⟩⟩ = 1
  preserves := fun p hp => by
    rw [lift_dtbr4_to_dtbr8_norm] at hp ⊢
    have h := MinedFam63QuaternionStratum.quatMonoid.unit_preserves_norm ⟨0, 0, 1, 0⟩ p (by decide)
    exact h.trans hp
  negWitness := ⟨2, 0, 0, 0⟩
  negBreaks := by decide

end MinedFam80
