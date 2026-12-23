import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5IP2HalfCutLB

/-!
# Stage5IP2Orthogonality

Exact integer **Hadamard / Lindsey-style sign-matrix orthogonality** for `IP2_k`:
  - Diagonal:     `∑_{x ∈ {0,1}^k} (-1)^(⟨x, a⟩ + ⟨x, a⟩) = 2^k`
  - Off-diagonal: `∑_{x ∈ {0,1}^k} (-1)^(⟨x, a⟩ + ⟨x, b⟩) = 0`  (for `a ≠ b`)

Pure `Int`, zero Mathlib, zero `sorry`, zero floats, zero RNG.
-/

namespace Stage5IP2Orthogonality

open Stage5SharpSATDAGBounds Stage5IP2HalfCutLB

/-- Exact sign character `χ : Bool → {-1, +1}`. -/
def chi (b : Bool) : Int := if b then -1 else 1

theorem chi_xor (p q : Bool) : chi (xor p q) = chi p * chi q := by
  cases p <;> cases q <;> rfl

/-- Exact sign-matrix Walsh sum `∑_{x ∈ xs} χ(⟨x, a⟩ ⊕ ⟨x, b⟩)`. -/
def walshSum (a b : List Bool) : List (List Bool) → Int
  | [] => 0
  | x :: rest => chi (xor (ip2 x a) (ip2 x b)) + walshSum a b rest

theorem walshSum_append (a b : List Bool) (xs ys : List (List Bool)) :
    walshSum a b (xs ++ ys) = walshSum a b xs + walshSum a b ys := by
  induction xs with
  | nil => simp [walshSum]
  | cons x rest ih =>
    simp only [List.cons_append, walshSum, ih]
    omega

theorem walshSum_map_cons (ha hb : Bool) (ta tb : List Bool) (c : Bool) (xs : List (List Bool)) :
    walshSum (ha :: ta) (hb :: tb) (xs.map (c :: ·)) =
    chi (xor (c && ha) (c && hb)) * walshSum ta tb xs := by
  induction xs with
  | nil => simp [walshSum]
  | cons x rest ih =>
    simp only [List.map_cons, walshSum, ip2, ih]
    have hsplit : chi (xor (xor (c && ha) (ip2 x ta)) (xor (c && hb) (ip2 x tb))) =
                  chi (xor (c && ha) (c && hb)) * chi (xor (ip2 x ta) (ip2 x tb)) := by
      simp only [chi_xor]
      grind
    rw [hsplit]
    grind

/-- Exact Shannon-style factorization of `walshSum` on `allAssigns (k + 1)`. -/
theorem walshSum_succ (ha hb : Bool) (ta tb : List Bool) (k : Nat) :
    walshSum (ha :: ta) (hb :: tb) (allAssigns (k + 1)) =
    (1 + chi (xor ha hb)) * walshSum ta tb (allAssigns k) := by
  change walshSum (ha :: ta) (hb :: tb)
    ((allAssigns k).map (false :: ·) ++ (allAssigns k).map (true :: ·)) = _
  rw [walshSum_append, walshSum_map_cons, walshSum_map_cons]
  have hf : chi (xor (false && ha) (false && hb)) = 1 := by cases ha <;> cases hb <;> rfl
  have ht : chi (xor (true && ha) (true && hb)) = chi (xor ha hb) := by cases ha <;> cases hb <;> rfl
  rw [hf, ht]
  grind

/-- **Diagonal Orthogonality:** `∑_{x ∈ {0,1}^k} (-1)^(⟨x, a⟩ + ⟨x, a⟩) = 2^k`. -/
theorem walshSum_diag : ∀ (k : Nat) (a : List Bool),
    walshSum a a (allAssigns k) = (2 : Int) ^ k
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, [] => by
    have hz : ∀ xs : List (List Bool), walshSum [] [] xs = (xs.length : Int) := fun xs => by
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        have hip : ip2 x [] = false := by cases x <;> rfl
        simp only [walshSum, hip, ih, List.length_cons, chi, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
        omega
    rw [hz, allAssigns_length]
    simp [Int.natCast_pow]
  | k + 1, ha :: ta => by
    rw [walshSum_succ]
    have hdiag : chi (xor ha ha) = 1 := by cases ha <;> rfl
    rw [hdiag, walshSum_diag k ta, Int.pow_succ]
    grind

/-- **Off-Diagonal Orthogonality:** for `a ≠ b` of equal length `k`, `walshSum a b (allAssigns k) = 0`. -/
theorem walshSum_offdiag : ∀ (k : Nat) (a b : List Bool),
    a.length = k → b.length = k → a ≠ b →
    walshSum a b (allAssigns k) = 0
  | 0, [], [], _, _, hne => absurd rfl hne
  | k + 1, ha :: ta, hb :: tb, hlenA, hlenB, hne => by
    rw [walshSum_succ]
    by_cases hhead : ha = hb
    · subst hhead
      have htail : ta ≠ tb := fun h => hne (by rw [h])
      have ha' : ta.length = k := by simp at hlenA; exact hlenA
      have hb' : tb.length = k := by simp at hlenB; exact hlenB
      rw [walshSum_offdiag k ta tb ha' hb' htail, Int.mul_zero]
    · have hchi : chi (xor ha hb) = -1 := by
        cases ha <;> cases hb <;> simp_all [chi]
      rw [hchi]; simp

/-- Verified concrete sweep across **`k ∈ {2, 4}`** (`4` and `16` on diagonal, `0` off-diagonal). -/
theorem ip2_orthogonality_sweep_2_4 :
    walshSum [true, false] [true, false] (allAssigns 2) = 4 ∧
    walshSum [true, false] [false, true] (allAssigns 2) = 0 ∧
    walshSum [true, false, true, false] [true, false, true, false] (allAssigns 4) = 16 ∧
    walshSum [true, false, true, false] [true, true, true, false] (allAssigns 4) = 0 :=
  ⟨ walshSum_diag 2 [true, false]
  , walshSum_offdiag 2 [true, false] [false, true] rfl rfl (by decide)
  , walshSum_diag 4 [true, false, true, false]
  , walshSum_offdiag 4 [true, false, true, false] [true, true, true, false] rfl rfl (by decide)
  ⟩

end Stage5IP2Orthogonality
