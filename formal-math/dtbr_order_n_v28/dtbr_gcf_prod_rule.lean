/-!
# SHADOWS-SPACE-001 (WP 6.55) — Universal `runGCF` Product-Rule Scaling Law (`dtbr_order_n_v28`)

Generalizes WP 6.54's single-step `gcf_det_scales_by_neg_b` to arbitrary finite sequences:
  1. `gcf_det_prod_all_prefixes`:
       `cfDet (runGCF ps s) = prodNegB ps * cfDet s`
     for ALL `ps : List (Int × Int)` and ALL `s : DTBR4`.
  2. `brouncker_4_matches_formula`:
     instantiates the general product rule on `[(2, 1), (2, 9), (2, 25), (2, 49)]`
     from `piSeed = ⟨1, 1, 1, 0⟩` yielding `-11025`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV28

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

def gcfStepDTBR (a b : Int) (s : DTBR4) : DTBR4 :=
  ⟨a * s.l0 + b * s.l2, a * s.l1 + b * s.l3, s.l0, s.l1⟩

def cfDet (s : DTBR4) : Int := s.l0 * s.l3 - s.l2 * s.l1

def runGCF : List (Int × Int) → DTBR4 → DTBR4
  | [], s => s
  | (a, b) :: rest, s => runGCF rest (gcfStepDTBR a b s)

def prodNegB : List (Int × Int) → Int
  | [] => 1
  | (_, b) :: rest => (-b) * prodNegB rest

private theorem gcf_det_scales_by_neg_b (a b : Int) (s : DTBR4) :
    cfDet (gcfStepDTBR a b s) = (-b) * cfDet s := by
  simp only [cfDet, gcfStepDTBR, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_sub]
  rw [show a * s.l0 * s.l1 = s.l0 * (a * s.l1) by ac_rfl]
  rw [show b * s.l2 * s.l1 = b * (s.l2 * s.l1) by ac_rfl]
  rw [show s.l0 * (b * s.l3) = b * (s.l0 * s.l3) by ac_rfl]
  omega

/-- 1. Universal product-rule scaling law across ALL finite generalized CF prefixes. -/
theorem gcf_det_prod_all_prefixes (ps : List (Int × Int)) (s : DTBR4) :
    cfDet (runGCF ps s) = prodNegB ps * cfDet s := by
  induction ps generalizing s with
  | nil => simp [runGCF, prodNegB]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [runGCF, prodNegB, ih, gcf_det_scales_by_neg_b]
    ac_rfl

def piSeed : DTBR4 := ⟨1, 1, 1, 0⟩

/-- 2. Concrete Brouncker `4/π` instantiation matching `prodNegB * cfDet piSeed = -11025`. -/
theorem brouncker_4_matches_formula :
    let ps := [(2, 1), (2, 9), (2, 25), (2, 49)]
    cfDet (runGCF ps piSeed) = prodNegB ps * cfDet piSeed ∧
    prodNegB ps * cfDet piSeed = -11025 := by
  refine ⟨gcf_det_prod_all_prefixes [(2, 1), (2, 9), (2, 25), (2, 49)] piSeed, by decide⟩

end DTBROrderNV28
