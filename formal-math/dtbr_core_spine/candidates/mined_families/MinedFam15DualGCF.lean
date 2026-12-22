import DTBRCore
namespace MinedFam15DualGCF
open DTBRCore
def dMul (x y : Int × Int) : Int × Int := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
def dAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def gcfStep (a b : Int) (m : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (p0, p1, q0, q1) := m
  (a * p0 + b * p1, p0, a * q0 + b * q1, q0)
def gcfDet (m : Int × Int × Int × Int) : Int := m.1 * m.2.2.2 - m.2.1 * m.2.2.1
def gcfRun : List (Int × Int) → Int × Int × Int × Int
  | [] => (1, 0, 0, 1)
  | (a, b) :: rest => gcfStep a b (gcfRun rest)
def gcfProdNegB : List (Int × Int) → Int
  | [] => 1
  | (_, b) :: rest => (-b) * gcfProdNegB rest

theorem dg_01_dmul_comm : ∀ x y : Int × Int, dMul x y = dMul y x := by intro ⟨a,b⟩ ⟨c,d⟩; simp only [dMul]; congr 1 <;> grind
theorem dg_02_dmul_assoc : ∀ x y z : Int × Int, dMul (dMul x y) z = dMul x (dMul y z) := by intro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; simp only [dMul]; congr 1 <;> grind
theorem dg_03_eps_sq_zero : dMul (0, 1) (0, 1) = (0, 0) := by decide
theorem dg_04_deriv_pow2 : ∀ x : Int, (dMul (x, 1) (x, 1)).2 = 2 * x := by intro x; simp [dMul]; grind
theorem dg_05_deriv_pow3 : ∀ x : Int, (dMul (dMul (x, 1) (x, 1)) (x, 1)).2 = 3 * x * x := by intro x; simp [dMul]; grind
theorem dg_06_deriv_pow4 : ∀ x : Int, (dMul (dMul (x, 1) (x, 1)) (dMul (x, 1) (x, 1))).2 = 4 * x * x * x := by intro x; simp [dMul]; grind
theorem dg_07_gcf_det_step : ∀ a b : Int, ∀ m : Int × Int × Int × Int, gcfDet (gcfStep a b m) = (-b) * gcfDet m := by intro a b ⟨p0,p1,q0,q1⟩; unfold gcfDet gcfStep; grind
theorem dg_08_gcf_det_universal : ∀ ps : List (Int × Int), gcfDet (gcfRun ps) = gcfProdNegB ps := by intro ps; induction ps with | nil => decide | cons p rest ih => obtain ⟨a,b⟩ := p; simp only [gcfRun, gcfProdNegB]; rw [dg_07_gcf_det_step, ih]
theorem dg_09_brouncker_prefix_1 : gcfDet (gcfRun [(2, 1)]) = gcfProdNegB [(2, 1)] := dg_08_gcf_det_universal [(2, 1)]
theorem dg_10_brouncker_prefix_2 : gcfDet (gcfRun [(2, 1), (2, 9)]) = gcfProdNegB [(2, 1), (2, 9)] := dg_08_gcf_det_universal [(2, 1), (2, 9)]
theorem dg_11_brouncker_prefix_3 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25)]
theorem dg_12_brouncker_prefix_4 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49)]
theorem dg_13_brouncker_prefix_5 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81)]
theorem dg_14_brouncker_prefix_6 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121)]
theorem dg_15_brouncker_prefix_7 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169)]
theorem dg_16_brouncker_prefix_8 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225)]
theorem dg_17_brouncker_prefix_9 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289)]
theorem dg_18_brouncker_prefix_10 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361)]
theorem dg_19_brouncker_prefix_11 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441)]
theorem dg_20_brouncker_prefix_12 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529)]
theorem dg_21_brouncker_prefix_13 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625)]
theorem dg_22_brouncker_prefix_14 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729)]
theorem dg_23_brouncker_prefix_15 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841)]
theorem dg_24_brouncker_prefix_16 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841), (2, 961)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841), (2, 961)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841), (2, 961)]
theorem dg_25_brouncker_prefix_17 : gcfDet (gcfRun [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841), (2, 961), (2, 1089)]) = gcfProdNegB [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841), (2, 961), (2, 1089)] := dg_08_gcf_det_universal [(2, 1), (2, 9), (2, 25), (2, 49), (2, 81), (2, 121), (2, 169), (2, 225), (2, 289), (2, 361), (2, 441), (2, 529), (2, 625), (2, 729), (2, 841), (2, 961), (2, 1089)]
end MinedFam15DualGCF
