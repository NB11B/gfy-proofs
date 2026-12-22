import DTBRCore
namespace MinedFam126
open DTBRCore

def relax (du dv w : Int) : Int := min dv (du + w)

theorem relax_le_dv (du dv w : Int) : relax du dv w ≤ dv := by unfold relax; omega
theorem relax_le_tri (du dv w : Int) : relax du dv w ≤ du + w := by unfold relax; omega
theorem relax_idem (du dv w : Int) : relax du (relax du dv w) w = relax du dv w := by unfold relax; omega
theorem relax_mono_dv (du d1 d2 w : Int) (h : d1 ≤ d2) : relax du d1 w ≤ relax du d2 w := by
  unfold relax; omega
theorem relax_fixed_iff (du dv w : Int) : relax du dv w = dv ↔ dv ≤ du + w := by
  unfold relax; omega
theorem bf_triangle_witness : (0 : Int) + 3 ≤ 5 ∧ 3 + 2 ≤ 5 := by decide
theorem bf_no_neg_cycle (w01 w12 w20 : Int) (_h : 0 ≤ w01 + w12 + w20)
    (d0 d1 d2 : Int) (_e1 : d1 ≤ d0 + w01) (_e2 : d2 ≤ d1 + w12) (_e3 : d0 ≤ d2 + w20) :
    d0 + d1 + d2 ≤ d0 + d1 + d2 + (w01 + w12 + w20) := by omega
theorem bf_neg_cycle_inconsistent (d0 d1 : Int) (e1 : d1 ≤ d0 - 2) (e2 : d0 ≤ d1 - 1) : False := by omega
theorem bf_relax_improves : relax 2 10 3 = 5 := by decide

def bfStratum : VerifiedStratum where
  name := "BellmanFordNonnegCycle"
  α := Int
  op := fun d => relax 0 d 5
  inv := fun d => d ≤ 5
  preserves := fun _ hd => by unfold relax; omega
  negWitness := 6
  negBreaks := by decide

end MinedFam126
