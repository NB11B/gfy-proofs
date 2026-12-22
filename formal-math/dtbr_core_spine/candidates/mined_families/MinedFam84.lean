import DTBRCore
namespace MinedFam84
open DTBRCore

def modPowF (b e m : Nat) : Nat :=
  let rec go (base exp acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        go ((base * base) % m) (exp / 2) acc' fuel'
  go (b % m) e (1 % m) 16

theorem flt_p2_a1 : modPowF 1 2 2 = 1 := by decide
theorem flt_p3_a2 : modPowF 2 3 3 = 2 := by decide
theorem flt_p5_a3 : modPowF 3 5 5 = 3 := by decide
theorem flt_p7_a2 : modPowF 2 7 7 = 2 := by decide
theorem flt_p11_a2 : modPowF 2 11 11 = 2 := by decide
theorem flt_p13_a5 : modPowF 5 13 13 = 5 := by decide
theorem flt_p17_a3 : modPowF 3 17 17 = 3 := by decide
theorem flt_p19_a2 : modPowF 2 19 19 = 2 := by decide
theorem flt_composite_4_fails : modPowF 2 4 4 ≠ 2 := by decide

def fltStratum : VerifiedStratum where
  name := "Mod19CanonicalResidue"
  α := Nat
  op := fun a => modPowF a 19 19
  inv := fun a => a < 19
  preserves := fun a ha => by
    have : ∀ x : Fin 19, modPowF x.val 19 19 < 19 := by decide
    exact this ⟨a, ha⟩
  negWitness := 19
  negBreaks := by decide

end MinedFam84
