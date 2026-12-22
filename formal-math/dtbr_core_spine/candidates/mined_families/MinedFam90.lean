import DTBRCore
import MinedFam53QuaternionUniversal
import MinedFam71
import MinedFam81
import MinedFam83
import MinedFam87
import SuperStrataCapstone43
namespace MinedFam90
open DTBRCore MinedFam53QuaternionUniversal MinedFam71 MinedFam81

theorem embed_dtbr8_to_dtbr16_norm (x : DTBR8) :
    sNorm ⟨x, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ = oNorm x := by
  cases x with | mk lo hi =>
    cases lo; cases hi; unfold sNorm oNorm qNorm; dsimp only; omega

theorem embed_dtbr4_to_dtbr16_norm (p : DTBR4) :
    sNorm ⟨⟨p, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ = qNorm p := by
  cases p; unfold sNorm oNorm qNorm; dsimp only; omega

theorem embed_dtbr8_to_dtbr16_mul (x y : DTBR8) :
    sMul ⟨x, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ ⟨y, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ =
    ⟨oMul x y, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ := by
  cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
      cases x1; cases x2; cases y1; cases y2
      unfold sMul oSub oAdd oMul oConj qAdd qMul qConj
      simp only [DTBR16.mk.injEq, DTBR8.mk.injEq, DTBR4.mk.injEq]
      refine ⟨⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩,
              ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩⟩⟩

theorem super43_len_reexport : SuperStrataCapstone43.allStrata43.length = 43 :=
  SuperStrataCapstone43.all_43_strata_count

theorem bary_l1_zero_iff_eq (x y : DTBR4) : MinedFam87.l1 x y = 0 ↔ x = y :=
  MinedFam87.l1_eq_zero_iff x y

theorem bary_mix01_mass (p : Int) (w : DTBR4) :
    MinedFam83.omega4 (MinedFam83.mix01 p w) = p * MinedFam83.omega4 w :=
  MinedFam83.mix01_mass_scale p w

theorem sedenion_zd_in_dtbr16 : sMul zdA zdB = sZero :=
  s_zero_divisor_witness

theorem defeq_dtbr4_inside_dtbr16 (p : DTBR4) :
    (⟨⟨p, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ : DTBR16).lo.lo = p := rfl

theorem defeq_super43_head :
    SuperStrataCapstone43.allStrata43.length = 43 :=
  SuperStrataCapstone43.all_43_strata_count

def bridgeR11Stratum : VerifiedStratum where
  name := "CrossBridgeR11DTBR16Norm"
  α := DTBR4
  op := qMul ⟨0, 0, 0, 1⟩
  inv := fun p => sNorm ⟨⟨p, ⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩⟩ = 1
  preserves := fun p hp => by
    rw [embed_dtbr4_to_dtbr16_norm] at hp ⊢
    have h : qNorm (qMul ⟨0, 0, 0, 1⟩ p) = qNorm ⟨0, 0, 0, 1⟩ * qNorm p := by
      cases p; exact q_norm_mul 0 0 0 1 _ _ _ _
    rw [h, hp]; decide
  negWitness := ⟨2, 0, 0, 0⟩
  negBreaks := by decide

end MinedFam90
