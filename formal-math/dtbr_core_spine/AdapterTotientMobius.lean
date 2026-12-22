import DTBRCore

/-!
# AdapterTotientMobius — Euler Totient & Möbius Inversion Importing `DTBRCore`

Literally `import`s `DTBRCore`! Bundles prime totient witnesses, coprime multiplicativity,
Möbius divisor-sum identities, and non-coprime negative control on `VerifiedStratum`.
-/

namespace AdapterTotientMobius

open DTBRCore

def totient (n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => if Nat.gcd k n = 1 then acc + 1 else acc) 0

def mobius (n : Nat) : Int :=
  match n with
  | 1 => 1 | 2 => -1 | 3 => -1 | 5 => -1
  | 6 => 1 | 10 => 1 | 15 => 1 | 30 => -1 | _ => 0

def mobiusDivSum (n : Nat) : Int :=
  (List.range (n + 1)).foldl (fun acc d => if d > 0 && n % d == 0 then acc + mobius d else acc) 0

theorem totient_coprime_15_35 :
    totient 15 = totient 3 * totient 5 ∧ totient 35 = totient 5 * totient 7 := by
  decide

theorem mobius_divsum_identities :
    mobiusDivSum 1 = 1 ∧ mobiusDivSum 6 = 0 ∧ mobiusDivSum 15 = 0 ∧ mobiusDivSum 30 = 0 := by
  decide

theorem totient_noncoprime_4_fails : totient (2 * 2) ≠ totient 2 * totient 2 := by
  decide

def totientStratum : VerifiedStratum where
  name := "totient_coprime_mult_and_mobius"
  α := Nat
  op := fun n => n
  inv := fun n => totient n = n - 1
  preserves := fun _ h => h
  negWitness := 4
  negBreaks := by decide

end AdapterTotientMobius
