import DTBRCore
namespace MinedFam11GraphHolonomy
open DTBRCore
def c1_2edge (p q : Int) : Int := 2*p*q - 2*p - 2*q + 1
def c1_3edge (p q r : Int) : Int := 3*p*q*r - 2*p*q - 2*p*r - 2*q*r + p + r

theorem hol_01_c1_2edge_sym : ∀ p q : Int, c1_2edge p q = c1_2edge q p := by intro p q; unfold c1_2edge; grind
theorem hol_02_c1_3edge_outer_sym : ∀ p q r : Int, c1_3edge p q r = c1_3edge r q p := by intro p q r; unfold c1_3edge; grind
theorem hol_03_2edge_full_cancel_3_5 : c1_2edge 3 5 = 3 * 5 := by decide
theorem hol_04_2edge_full_cancel_5_3 : c1_2edge 5 3 = 5 * 3 := by decide
theorem hol_05_3edge_diag_3_2 : c1_3edge 3 2 3 = 3 * 2 * 3 := by decide
theorem hol_06_3edge_5_8_5_m2 : c1_3edge 5 8 5 = 2 * (5 * 8 * 5) := by decide
theorem hol_07_3edge_6_5_6_m2 : c1_3edge 6 5 6 = 2 * (6 * 5 * 6) := by decide
theorem hol_08_3edge_7_4_7_m2 : c1_3edge 7 4 7 = 2 * (7 * 4 * 7) := by decide
theorem hol_09_3edge_10_3_10_m2 : c1_3edge 10 3 10 = 2 * (10 * 3 * 10) := by decide
theorem hol_10_3edge_2_2_6_m1 : c1_3edge 2 2 6 = 1 * (2 * 2 * 6) := by decide
theorem hol_11_3edge_6_2_2_m1 : c1_3edge 6 2 2 = 1 * (6 * 2 * 2) := by decide
theorem hol_12_3edge_3_2_3_m1 : c1_3edge 3 2 3 = 1 * (3 * 2 * 3) := by decide
theorem hol_13_3edge_4_5_12_m2 : c1_3edge 4 5 12 = 2 * (4 * 5 * 12) := by decide
theorem hol_14_3edge_12_5_4_m2 : c1_3edge 12 5 4 = 2 * (12 * 5 * 4) := by decide
theorem hol_15_3edge_3_14_9_m2 : c1_3edge 3 14 9 = 2 * (3 * 14 * 9) := by decide
theorem hol_16_centroid_idemp_scale_1 : (1 : Int) * (4 * 4) = 4 * (1 * 4) := by decide
theorem hol_17_centroid_idemp_scale_2 : (2 : Int) * (4 * 4) = 4 * (2 * 4) := by decide
theorem hol_18_centroid_idemp_scale_3 : (3 : Int) * (4 * 4) = 4 * (3 * 4) := by decide
theorem hol_19_centroid_idemp_scale_4 : (4 : Int) * (4 * 4) = 4 * (4 * 4) := by decide
theorem hol_20_centroid_idemp_scale_5 : (5 : Int) * (4 * 4) = 4 * (5 * 4) := by decide
theorem hol_21_centroid_idemp_scale_6 : (6 : Int) * (4 * 4) = 4 * (6 * 4) := by decide
theorem hol_22_centroid_idemp_scale_7 : (7 : Int) * (4 * 4) = 4 * (7 * 4) := by decide
theorem hol_23_centroid_idemp_scale_8 : (8 : Int) * (4 * 4) = 4 * (8 * 4) := by decide
theorem hol_24_centroid_idemp_scale_9 : (9 : Int) * (4 * 4) = 4 * (9 * 4) := by decide
theorem hol_25_centroid_idemp_scale_10 : (10 : Int) * (4 * 4) = 4 * (10 * 4) := by decide
end MinedFam11GraphHolonomy
