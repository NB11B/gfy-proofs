import DTBRCore
import AdapterRNS
namespace MinedFam70RNSCRTBounds
open DTBRCore AdapterRNS

theorem crt_mod_prod_pos (m1 m2 : Nat) (h1 : 0 < m1) (h2 : 0 < m2) :
    0 < m1 * m2 :=
  Nat.mul_pos h1 h2

theorem rns_add_mod_sound (a b m : Nat) :
    (a + b) % m = (a % m + b % m) % m :=
  Nat.add_mod a b m

theorem rns_mul_mod_sound (a b m : Nat) :
    (a * b) % m = ((a % m) * (b % m)) % m :=
  Nat.mul_mod a b m

theorem crt_unique_pair_coprime (m1 m2 x y : Nat) (hcop : Nat.Coprime m1 m2)
    (hx : x < m1 * m2) (hy : y < m1 * m2)
    (h1 : x % m1 = y % m1) (h2 : x % m2 = y % m2) : x = y := by
  exact crt_unique_mod_prod x y m1 m2 hcop hx hy h1 h2

def rnsCrtRangeStratum : VerifiedStratum where
  name := "RNSCanonicalRange"
  α := Nat
  op := fun x => x % 15
  inv := fun x => x < 15
  preserves := fun x _ => Nat.mod_lt x (by decide)
  negWitness := 15
  negBreaks := by decide

end MinedFam70RNSCRTBounds
