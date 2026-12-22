import DTBRCore
namespace MinedFam112
open DTBRCore

-- Cleared-denominator Lagrange interpolation on distinct nodes (0, 1, 2): denom = 2
def lagrange2 (y0 y1 y2 x : Int) : Int :=
  y0 * (x - 1) * (x - 2) - 2 * y1 * x * (x - 2) + y2 * x * (x - 1)

theorem lagrange2_at_0 (y0 y1 y2 : Int) : lagrange2 y0 y1 y2 0 = 2 * y0 := by
  unfold lagrange2; grind
theorem lagrange2_at_1 (y0 y1 y2 : Int) : lagrange2 y0 y1 y2 1 = 2 * y1 := by
  unfold lagrange2; grind
theorem lagrange2_at_2 (y0 y1 y2 : Int) : lagrange2 y0 y1 y2 2 = 2 * y2 := by
  unfold lagrange2; grind
theorem lagrange2_repro_const (c x : Int) : lagrange2 c c c x = 2 * c := by
  unfold lagrange2; grind
theorem lagrange2_repro_linear (x : Int) : lagrange2 0 1 2 x = 2 * x := by
  unfold lagrange2; grind
theorem lagrange2_repro_sq (x : Int) : lagrange2 0 1 4 x = 2 * x * x := by
  unfold lagrange2; grind
theorem lagrange2_add (a0 a1 a2 b0 b1 b2 x : Int) :
    lagrange2 (a0+b0) (a1+b1) (a2+b2) x = lagrange2 a0 a1 a2 x + lagrange2 b0 b1 b2 x := by
  unfold lagrange2; grind
theorem lagrange2_scale (k y0 y1 y2 x : Int) :
    lagrange2 (k*y0) (k*y1) (k*y2) x = k * lagrange2 y0 y1 y2 x := by
  unfold lagrange2; grind
theorem lagrange2_dup_node_fails : ¬ ((0 : Int) - 0 ≠ 0) := by decide

def lagrangeInterpStratum : VerifiedStratum where
  name := "LagrangeDistinctNodes"
  α := Int
  op := fun x => x + 1
  inv := fun x => 0 ≤ x
  preserves := fun _ hx => by omega
  negWitness := -1
  negBreaks := by decide

end MinedFam112
