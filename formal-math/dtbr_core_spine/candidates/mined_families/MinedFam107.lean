import DTBRCore
namespace MinedFam107
open DTBRCore

-- CRC-4 with generator x^4 + x + 1 (0b10011 = 19)
def crc4Step (poly msg : Nat) (i : Nat) : Nat :=
  if (msg &&& (1 <<< (i + 4))) != 0 then Nat.xor msg (poly <<< i) else msg
def crc4Rem (poly msg : Nat) : Nat :=
  let m3 := crc4Step poly msg 3
  let m2 := crc4Step poly m3 2
  let m1 := crc4Step poly m2 1
  crc4Step poly m1 0

theorem crc4_zero : crc4Rem 19 0 = 0 := by decide
theorem crc4_gen_zero : crc4Rem 19 19 = 0 := by decide
theorem crc4_gen_x2 : crc4Rem 19 (19 <<< 2) = 0 := by decide
theorem crc4_err_1bit : crc4Rem 19 1 ≠ 0 := by decide
theorem crc4_err_2bit : crc4Rem 19 3 ≠ 0 := by decide
theorem crc4_err_3bit : crc4Rem 19 7 ≠ 0 := by decide
theorem crc4_err_4bit : crc4Rem 19 15 ≠ 0 := by decide
theorem crc4_lt_16_1 : crc4Rem 19 (1 <<< 4) < 16 := by decide
theorem crc4_reducible_misses : crc4Rem 18 18 = 0 := by decide

def crc4Stratum : VerifiedStratum where
  name := "CRC4CodewordZero"
  α := Nat
  op := id
  inv := fun m => crc4Rem 19 m = 0
  preserves := fun _ hm => hm
  negWitness := 1
  negBreaks := by decide

end MinedFam107
