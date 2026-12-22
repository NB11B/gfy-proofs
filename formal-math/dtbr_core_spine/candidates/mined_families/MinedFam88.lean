import DTBRCore
import AdapterRNS
namespace MinedFam88
open DTBRCore AdapterRNS

theorem crt_3_5_witness : 8 % 3 = 2 ∧ 8 % 5 = 3 ∧ 8 < 15 := by decide
theorem crt_5_7_witness : 23 % 5 = 3 ∧ 23 % 7 = 2 ∧ 23 < 35 := by decide
theorem crt_3_5_7_witness : 23 % 3 = 2 ∧ 23 % 5 = 3 ∧ 23 % 7 = 2 ∧ 23 < 105 := by decide
theorem crt_7_11_witness : 58 % 7 = 2 ∧ 58 % 11 = 3 ∧ 58 < 77 := by decide
theorem crt_11_13_witness : 100 % 11 = 1 ∧ 100 % 13 = 9 ∧ 100 < 143 := by decide
theorem crt_unique_3_5 (x y : Nat) (hx : x < 15) (hy : y < 15)
    (h3 : x % 3 = y % 3) (h5 : x % 5 = y % 5) : x = y :=
  crt_unique_mod_prod x y 3 5 (by decide) hx hy h3 h5
theorem crt_unique_5_7 (x y : Nat) (hx : x < 35) (hy : y < 35)
    (h5 : x % 5 = y % 5) (h7 : x % 7 = y % 7) : x = y :=
  crt_unique_mod_prod x y 5 7 (by decide) hx hy h5 h7
theorem crt_unique_7_11 (x y : Nat) (hx : x < 77) (hy : y < 77)
    (h7 : x % 7 = y % 7) (h11 : x % 11 = y % 11) : x = y :=
  crt_unique_mod_prod x y 7 11 (by decide) hx hy h7 h11
theorem crt_alias_4_6 : 0 % 4 = 12 % 4 ∧ 0 % 6 = 12 % 6 ∧ 0 ≠ 12 := by decide

def crtConstructStratum : VerifiedStratum where
  name := "CRTMod105Canonical"
  α := Nat
  op := fun x => x % 105
  inv := fun x => x < 105
  preserves := fun x _ => Nat.mod_lt x (by decide)
  negWitness := 105
  negBreaks := by decide

end MinedFam88
