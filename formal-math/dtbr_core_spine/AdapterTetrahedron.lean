import DTBRCore

/-!
# AdapterTetrahedron — The Single 3-Simplex `Δ³` (`DTBRCore.DTBR4`) Acts Everywhere

Literally instantiates S₄ Coxeter generators, braid relations, 4-cycle, weight-conserving
`tripleFace23` right-zero projection, and the `K₄` centroid projector `J₄` directly on
`DTBRCore.DTBR4`!
-/

namespace AdapterTetrahedron

open DTBRCore

def omega (s : DTBR4) : Int := s.w0 + s.w1 + s.w2 + s.w3

def swap01 (s : DTBR4) : DTBR4 := ⟨s.w1, s.w0, s.w2, s.w3⟩
def swap12 (s : DTBR4) : DTBR4 := ⟨s.w0, s.w2, s.w1, s.w3⟩
def swap23 (s : DTBR4) : DTBR4 := ⟨s.w0, s.w1, s.w3, s.w2⟩

def tripleFace23 (s : DTBR4) : DTBR4 :=
  let om := omega s
  ⟨2 * om, om, 0, 0⟩

def k4CentroidScaled (s : DTBR4) : DTBR4 :=
  let om := omega s
  ⟨om, om, om, om⟩

def scale4 (s : DTBR4) : DTBR4 := ⟨4 * s.w0, 4 * s.w1, 4 * s.w2, 4 * s.w3⟩

-- S₄ Coxeter relations directly on DTBR4
theorem swap01_invol (s : DTBR4) : Comp swap01 swap01 s = s := by
  cases s; rfl

theorem braid_01_12 (s : DTBR4) :
    Comp swap01 (Comp swap12 swap01) s = Comp swap12 (Comp swap01 swap12) s := by
  cases s; rfl

theorem braid_12_23 (s : DTBR4) :
    Comp swap12 (Comp swap23 swap12) s = Comp swap23 (Comp swap12 swap23) s := by
  cases s; rfl

theorem coxeter_4cycle_order4 (s : DTBR4) :
    Iter (Comp swap01 (Comp swap12 swap23)) 4 s = s := by
  cases s; rfl

-- Weight conservation on S₄ and K₄ centroid
theorem swap01_conserves_omega (s : DTBR4) : omega (swap01 s) = omega s := by
  cases s; simp only [omega, swap01]; grind

theorem swap12_conserves_omega (s : DTBR4) : omega (swap12 s) = omega s := by
  cases s; simp only [omega, swap12]; grind

theorem swap23_conserves_omega (s : DTBR4) : omega (swap23 s) = omega s := by
  cases s; simp only [omega, swap23]; grind

-- Right-zero absorption: tripleFace23 ∘ f = tripleFace23 for ANY omega-conserving f!
theorem tripleFace23_right_reset (f : DTBR4 → DTBR4)
    (hf : ∀ s : DTBR4, omega (f s) = omega s) (s : DTBR4) :
    Comp tripleFace23 f s = tripleFace23 s := by
  simp only [Comp, tripleFace23, hf s]

-- K₄ centroid projector J₄ is idempotent up to scalar 4 (rank-1 tetrahedral fixed point!)
theorem k4_centroid_idempotent_scaled (s : DTBR4) :
    Comp k4CentroidScaled k4CentroidScaled s = scale4 (k4CentroidScaled s) := by
  cases s
  simp only [Comp, k4CentroidScaled, omega, scale4]
  congr 1 <;> grind

-- Leaky operator negative control (breaks omega conservation)
def leakyOp (s : DTBR4) : DTBR4 := ⟨s.w0 + 1, s.w1, s.w2, s.w3⟩

def tetraStratum : VerifiedStratum where
  name := "delta3_s4_omega_conservation"
  α := DTBR4
  op := swap01
  inv := fun s => omega s = 1
  preserves := fun s hs => by rw [swap01_conserves_omega, hs]
  negWitness := leakyOp ⟨1, 0, 0, 0⟩
  negBreaks := by decide

end AdapterTetrahedron
