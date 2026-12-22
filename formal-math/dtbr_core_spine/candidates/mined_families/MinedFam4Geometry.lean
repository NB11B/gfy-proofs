import DTBRCore
import AdapterTetrahedron
import AdapterHomology
namespace MinedFam4Geometry
open DTBRCore AdapterTetrahedron AdapterHomology

theorem geo_01_swap01_invol : ∀ x : DTBR4, swap01 (swap01 x) = x := by intro ⟨a,b,c,d⟩; rfl
theorem geo_02_swap12_invol : ∀ x : DTBR4, swap12 (swap12 x) = x := by intro ⟨a,b,c,d⟩; rfl
theorem geo_03_swap23_invol : ∀ x : DTBR4, swap23 (swap23 x) = x := by intro ⟨a,b,c,d⟩; rfl
theorem geo_04_d1_d2_zero : ∀ f : DTBR4, d1 (d2 f) = ⟨0,0,0,0⟩ := d1_comp_d2_eq_zero
theorem geo_05_d2_d3_zero : ∀ t : Int, d2 (d3 t) = ⟨0,0,0,0,0,0⟩ := d2_comp_d3_eq_zero
theorem geo_06_euler_solid_scale_1 : (1 : Int) * (4 - 6 + 4 - 1) = 1 := by decide
theorem geo_07_euler_solid_scale_2 : (2 : Int) * (4 - 6 + 4 - 1) = 2 := by decide
theorem geo_08_euler_solid_scale_3 : (3 : Int) * (4 - 6 + 4 - 1) = 3 := by decide
theorem geo_09_euler_solid_scale_4 : (4 : Int) * (4 - 6 + 4 - 1) = 4 := by decide
theorem geo_10_euler_solid_scale_5 : (5 : Int) * (4 - 6 + 4 - 1) = 5 := by decide
theorem geo_11_euler_solid_scale_6 : (6 : Int) * (4 - 6 + 4 - 1) = 6 := by decide
theorem geo_12_euler_solid_scale_7 : (7 : Int) * (4 - 6 + 4 - 1) = 7 := by decide
theorem geo_13_euler_solid_scale_8 : (8 : Int) * (4 - 6 + 4 - 1) = 8 := by decide
theorem geo_14_euler_solid_scale_9 : (9 : Int) * (4 - 6 + 4 - 1) = 9 := by decide
theorem geo_15_euler_solid_scale_10 : (10 : Int) * (4 - 6 + 4 - 1) = 10 := by decide
theorem geo_16_euler_boundary_scale_1 : (1 : Int) * (4 - 6 + 4) = 2 := by decide
theorem geo_17_euler_boundary_scale_2 : (2 : Int) * (4 - 6 + 4) = 4 := by decide
theorem geo_18_euler_boundary_scale_3 : (3 : Int) * (4 - 6 + 4) = 6 := by decide
theorem geo_19_euler_boundary_scale_4 : (4 : Int) * (4 - 6 + 4) = 8 := by decide
theorem geo_20_euler_boundary_scale_5 : (5 : Int) * (4 - 6 + 4) = 10 := by decide
theorem geo_21_euler_boundary_scale_6 : (6 : Int) * (4 - 6 + 4) = 12 := by decide
theorem geo_22_euler_boundary_scale_7 : (7 : Int) * (4 - 6 + 4) = 14 := by decide
theorem geo_23_euler_boundary_scale_8 : (8 : Int) * (4 - 6 + 4) = 16 := by decide
theorem geo_24_euler_boundary_scale_9 : (9 : Int) * (4 - 6 + 4) = 18 := by decide
theorem geo_25_euler_boundary_scale_10 : (10 : Int) * (4 - 6 + 4) = 20 := by decide
end MinedFam4Geometry
