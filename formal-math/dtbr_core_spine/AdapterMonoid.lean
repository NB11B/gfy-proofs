import DTBRCore

/-!
# AdapterMonoid — Real `MonoidInvariant` Instantiations Importing `DTBRCore`

Zero duplicated norm-conservation proofs: Brahmagupta-Pell, Quaternions, Eisenstein, and 2×2 Matrices
literally ARE terms of type `DTBRCore.MonoidInvariant`!
-/

namespace AdapterMonoid

open DTBRCore

/-- 1. Brahmagupta-Pell quadratic ring `Z[√d]` as a `DTBRCore.MonoidInvariant`. -/
def pellMonoid (d : Int) : MonoidInvariant where
  α := Int × Int
  mul := fun ⟨a, b⟩ ⟨p, q⟩ => (a * p + d * b * q, a * q + b * p)
  one := (1, 0)
  norm := fun ⟨a, b⟩ => a * a - d * b * b
  norm_one := by grind
  norm_mul := fun ⟨a, b⟩ ⟨p, q⟩ => by grind

/-- 2. Hamilton Quaternions `ℍ` (Euler four-square identity) as a `DTBRCore.MonoidInvariant`. -/
def quatMonoid : MonoidInvariant where
  α := DTBR4
  mul := fun x y =>
    ⟨x.w0*y.w0 - x.w1*y.w1 - x.w2*y.w2 - x.w3*y.w3,
     x.w0*y.w1 + x.w1*y.w0 + x.w2*y.w3 - x.w3*y.w2,
     x.w0*y.w2 - x.w1*y.w3 + x.w2*y.w0 + x.w3*y.w1,
     x.w0*y.w3 + x.w1*y.w2 - x.w2*y.w1 + x.w3*y.w0⟩
  one := ⟨1, 0, 0, 0⟩
  norm := fun x => x.w0*x.w0 + x.w1*x.w1 + x.w2*x.w2 + x.w3*x.w3
  norm_one := by grind
  norm_mul := fun x y => by cases x; cases y; simp only []; grind

/-- 3. Eisenstein integers `Z[ω]` as a `DTBRCore.MonoidInvariant`. -/
def eisensteinMonoid : MonoidInvariant where
  α := Int × Int
  mul := fun ⟨a, b⟩ ⟨c, d⟩ => (a * c - b * d, a * d + b * c - b * d)
  one := (1, 0)
  norm := fun ⟨a, b⟩ => a * a - a * b + b * b
  norm_one := by grind
  norm_mul := fun ⟨a, b⟩ ⟨c, d⟩ => by grind

/-- 4. 2×2 integer matrices `M₂(Z)` as a `DTBRCore.MonoidInvariant`. -/
def mat2Monoid : MonoidInvariant where
  α := DTBR4 -- (a, b, c, d)
  mul := fun x y =>
    ⟨x.w0*y.w0 + x.w1*y.w2, x.w0*y.w1 + x.w1*y.w3,
     x.w2*y.w0 + x.w3*y.w2, x.w2*y.w1 + x.w3*y.w3⟩
  one := ⟨1, 0, 0, 1⟩
  norm := fun x => x.w0*x.w3 - x.w1*x.w2
  norm_one := by grind
  norm_mul := fun x y => by cases x; cases y; simp only []; grind

-- One-line inherited unit-norm iteration theorems from DTBRCore!
theorem pell_iter_unit_preserves_norm (d : Int) (u x : Int × Int)
    (hu : (pellMonoid d).norm u = 1) (k : Nat) :
    (pellMonoid d).norm (Iter (fun s => (pellMonoid d).mul u s) k x) = (pellMonoid d).norm x :=
  (pellMonoid d).iter_unit_preserves_norm u x hu k

theorem quat_unit_preserves_norm (u x : DTBR4) (hu : quatMonoid.norm u = 1) :
    quatMonoid.norm (quatMonoid.mul u x) = quatMonoid.norm x :=
  quatMonoid.unit_preserves_norm u x hu

theorem eisenstein_iter_unit_preserves_norm (u x : Int × Int)
    (hu : eisensteinMonoid.norm u = 1) (k : Nat) :
    eisensteinMonoid.norm (Iter (fun s => eisensteinMonoid.mul u s) k x) = eisensteinMonoid.norm x :=
  eisensteinMonoid.iter_unit_preserves_norm u x hu k

theorem mat2_sl2_preserves_det (u x : DTBR4) (hu : mat2Monoid.norm u = 1) :
    mat2Monoid.norm (mat2Monoid.mul u x) = mat2Monoid.norm x :=
  mat2Monoid.unit_preserves_norm u x hu

-- Real VerifiedStratum instance bundling positive preservation + sharp negative control!
def pellUnitStratum : VerifiedStratum where
  name := "pell_sqrt3_unit_norm"
  α := Int × Int
  op := fun s => (pellMonoid 3).mul (2, 1) s
  inv := fun s => (pellMonoid 3).norm s = 1
  preserves := fun s hs => by
    rw [(pellMonoid 3).unit_preserves_norm (2, 1) s (by decide), hs]
  negWitness := (2, 0)
  negBreaks := by decide

end AdapterMonoid
