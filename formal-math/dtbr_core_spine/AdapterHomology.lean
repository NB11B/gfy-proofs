import DTBRCore

/-!
# AdapterHomology — Simplicial Homology `∂² = 0` on the Tetrahedron `Δ³` (Pillar 5)

Explicit oriented boundary maps over `Int` on the 3-simplex `Δ³` (`DTBRCore.DTBR4`):
  - `C₃ = Int` (1 oriented 3-cell `[0,1,2,3]`)
  - `C₂ = DTBR4` (4 oriented faces: `[1,2,3], [0,2,3], [0,1,3], [0,1,2]`)
  - `C₁ = Edge6` (6 oriented edges: `01, 02, 03, 12, 13, 23`)
  - `C₀ = DTBR4` (4 vertices: `0, 1, 2, 3`)
Proves universally **`∂₁ ∘ ∂₂ = 0`** and **`∂₂ ∘ ∂₃ = 0`**, plus Euler characteristics
`χ(Δ³) = 1` and `χ(∂Δ³) = 2`, and unsigned-orientation negative control!
-/

namespace AdapterHomology

open DTBRCore

structure Edge6 where
  e01 : Int
  e02 : Int
  e03 : Int
  e12 : Int
  e13 : Int
  e23 : Int

-- ∂₃ [0,1,2,3] = [1,2,3] - [0,2,3] + [0,1,3] - [0,1,2]
def d3 (t : Int) : DTBR4 := ⟨t, -t, t, -t⟩

-- ∂₂ on (f0=[1,2,3], f1=[0,2,3], f2=[0,1,3], f3=[0,1,2])
-- ∂[1,2,3] = e23 - e13 + e12
-- ∂[0,2,3] = e23 - e03 + e02
-- ∂[0,1,3] = e13 - e03 + e01
-- ∂[0,1,2] = e12 - e02 + e01
def d2 (f : DTBR4) : Edge6 :=
  { e01 := f.w2 + f.w3,
    e02 := f.w1 - f.w3,
    e03 := -f.w1 - f.w2,
    e12 := f.w0 + f.w3,
    e13 := -f.w0 + f.w2,
    e23 := f.w0 + f.w1 }

-- ∂₁ [i,j] = v_j - v_i
def d1 (e : Edge6) : DTBR4 :=
  { w0 := -e.e01 - e.e02 - e.e03,
    w1 := e.e01 - e.e12 - e.e13,
    w2 := e.e02 + e.e12 - e.e23,
    w3 := e.e03 + e.e13 + e.e23 }

-- Universal nilpotency: ∂₁ ∘ ∂₂ = 0 on ALL 2-chains!
theorem d1_comp_d2_eq_zero (f : DTBR4) : d1 (d2 f) = ⟨0, 0, 0, 0⟩ := by
  cases f
  simp only [d1, d2]
  congr 1 <;> grind

-- Universal nilpotency: ∂₂ ∘ ∂₃ = 0 on ALL 3-chains!
theorem d2_comp_d3_eq_zero (t : Int) : d2 (d3 t) = ⟨0, 0, 0, 0, 0, 0⟩ := by
  simp only [d2, d3]
  congr 1 <;> grind

-- Euler characteristics of solid tetrahedron Δ³ and its boundary sphere ∂Δ³ ≅ S²
theorem euler_char_tetra_solid : (4 : Int) - 6 + 4 - 1 = 1 := by decide
theorem euler_char_tetra_boundary : (4 : Int) - 6 + 4 = 2 := by decide

-- Negative control: dropping alternating signs in ∂₃ breaks ∂₂ ∘ ∂₃ = 0!
def badD3 (t : Int) : DTBR4 := ⟨t, t, t, t⟩
theorem bad_unsigned_d2_d3_nonzero : d2 (badD3 1) ≠ ⟨0, 0, 0, 0, 0, 0⟩ := by
  intro h
  have : (2 : Int) = 0 := congrArg Edge6.e01 h
  omega

def homologyStratum : VerifiedStratum where
  name := "delta3_boundary_nilpotency_d2_eq_0"
  α := DTBR4
  op := fun s => d1 (d2 s)
  inv := fun s => s = ⟨0, 0, 0, 0⟩
  preserves := fun s _ => d1_comp_d2_eq_zero s
  negWitness := ⟨1, 0, 0, 0⟩
  negBreaks := by decide

end AdapterHomology
