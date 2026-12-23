import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5InclusionPigeonholeShannon

/-!
# Stage5ParityOBDDCollision

Instantiates `Stage5InclusionPigeonholeShannon.encoder_collision_of_gt_keyVol`
directly on a concrete **parity-cut / hidden-bit CNF/OBDD family** across
`n ∈ {2, 4, 8}` with an explicit adversarial modulo routing encoder.
Zero Mathlib, zero `sorry`, zero floats, zero RNG.
-/

namespace Stage5ParityOBDDCollision

open Stage5SharpSATDAGBounds Stage5InclusionPigeonholeShannon

/-- XOR parity of a Boolean assignment. -/
def xorBits : List Bool → Bool
  | [] => false
  | b :: rest => xor b (xorBits rest)

/-- Even-parity formula family (classic hard OBDD / resolution benchmark). -/
def evenParityF (bs : List Bool) : Bool := !xorBits bs

/-- Little-endian numeric value of a Boolean assignment. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | false :: rest => 2 * bitsToNat rest
  | true :: rest => 2 * bitsToNat rest + 1

/-- Explicit adversarial routing encoder projecting onto a `w`-bit cut (`< keyVol w`). -/
def advModEncoder (w : Nat) (bs : List Bool) : Nat :=
  bitsToNat bs % keyVol w

theorem advModEncoder_bound (w : Nat) (bs : List Bool) :
    advModEncoder w bs < keyVol w := by
  unfold advModEncoder keyVol
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Helper: `allAssigns n` contains no duplicate assignments. -/
theorem allAssigns_nodup : ∀ n : Nat, (allAssigns n).Nodup
  | 0 => by simp [allAssigns]
  | n + 1 => by
    have ih := allAssigns_nodup n
    unfold allAssigns
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ih.map (false :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2)
    · exact ih.map (true :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2)
    · intro a ha b hb hab
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
      injection hab with hhead _
      cases hhead

/-- **Exact `#SAT` of even parity on `{0, 1}^(n+1)` is `2^n` (exact half-cut split).** -/
theorem evenParity_half_sat (n : Nat) :
    countSat evenParityF (allAssigns (n + 1)) = 2 ^ n := by
  rw [shannon_expansion]
  have hflip : ∀ xs : List (List Bool),
      countSat (fun a => evenParityF (true :: a)) xs =
      countSat (fun a => !evenParityF (false :: a)) xs := by
    intro xs
    unfold countSat
    congr 1
    exact List.filter_congr fun a _ => by
      unfold evenParityF xorBits
      cases xorBits a <;> rfl
  rw [hflip, countSat_partition]

/-- **General Parity-Cut Collision Theorem:**
    ANY routing encoder mapping the `n + 1`-variable frontier into a width-`n`
    cut (`< keyVol n = 2^n`) MUST collide on two distinct assignments. -/
theorem parity_cut_collision (n : Nat) (enc : List Bool → Nat)
    (hbound : ∀ a ∈ allAssigns (n + 1), enc a < keyVol n) :
    ∃ a ∈ allAssigns (n + 1), ∃ b ∈ allAssigns (n + 1), a ≠ b ∧ enc a = enc b := by
  refine encoder_collision_of_gt_keyVol (allAssigns (n + 1)) (allAssigns_nodup (n + 1)) enc n hbound ?_
  rw [allAssigns_length]
  unfold keyVol
  rw [Nat.pow_succ]
  have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
  omega

/-- Concrete **`n ∈ {2, 4, 8}`** sweep with the explicit adversarial modulo encoder `advModEncoder`:
    every width-`(n - 1)` cut MUST collide, and `evenParityF` has exact `#SAT = 2^(n-1)`. -/
theorem parity_cut_adv_sweep_2_4_8 :
    (∃ a ∈ allAssigns 2, ∃ b ∈ allAssigns 2, a ≠ b ∧ advModEncoder 1 a = advModEncoder 1 b) ∧
    (∃ a ∈ allAssigns 4, ∃ b ∈ allAssigns 4, a ≠ b ∧ advModEncoder 3 a = advModEncoder 3 b) ∧
    (∃ a ∈ allAssigns 8, ∃ b ∈ allAssigns 8, a ≠ b ∧ advModEncoder 7 a = advModEncoder 7 b) ∧
    (countSat evenParityF (allAssigns 2) = 2 ∧
     countSat evenParityF (allAssigns 4) = 8 ∧
     countSat evenParityF (allAssigns 8) = 128) :=
  ⟨ parity_cut_collision 1 (advModEncoder 1) (fun a _ => advModEncoder_bound 1 a)
  , parity_cut_collision 3 (advModEncoder 3) (fun a _ => advModEncoder_bound 3 a)
  , parity_cut_collision 7 (advModEncoder 7) (fun a _ => advModEncoder_bound 7 a)
  , ⟨evenParity_half_sat 1, evenParity_half_sat 3, evenParity_half_sat 7⟩
  ⟩

end Stage5ParityOBDDCollision
