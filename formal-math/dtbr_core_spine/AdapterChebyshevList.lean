import DTBRCore
import AdapterProbability
import AdapterChebyshev

/-!
# AdapterChebyshevList — Universal Finite-List Cleared-Denominator Chebyshev

Generalizes `AdapterChebyshev.chebyshev_inequality_dtbr4` from 4-lane `DTBR4`
to arbitrary finite `List (Int × Int)` distributions of `(value, weight)` pairs,
and recovers the 4-lane `DTBR4` theorem directly as an instance.
Zero floats, zero Mathlib, zero `sorry`, zero warnings.
-/

namespace AdapterChebyshevList

open DTBRCore AdapterProbability AdapterChebyshev

def omegaList : List (Int × Int) → Int
  | [] => 0
  | (_, wi) :: xs => wi + omegaList xs

def expNumList : List (Int × Int) → Int
  | [] => 0
  | (xi, wi) :: xs => xi * wi + expNumList xs

def chebTailList (t μ Ω : Int) : List (Int × Int) → Int
  | [] => 0
  | (xi, wi) :: xs =>
      (if t ≤ ((Ω * xi - μ).natAbs : Int) then wi else 0) + chebTailList t μ Ω xs

def chebRhsList (μ Ω : Int) : List (Int × Int) → Int
  | [] => 0
  | (xi, wi) :: xs =>
      sq (Ω * xi - μ) * wi + chebRhsList μ Ω xs

theorem cheb_term_le (t z wi : Int) (ht : 0 ≤ t) (hwi : 0 ≤ wi) :
    sq t * (if t ≤ (z.natAbs : Int) then wi else 0) ≤ sq z * wi := by
  split
  · rename_i htz
    have hsq : sq t ≤ sq z := by
      unfold sq
      have hza : sq (z.natAbs : Int) = sq z := by
        unfold sq
        by_cases hz : 0 ≤ z
        · have : (z.natAbs : Int) = z := by omega
          rw [this]
        · have : (z.natAbs : Int) = -z := by omega
          rw [this]; grind
      unfold sq at hza
      rw [← hza]
      exact Int.mul_le_mul htz htz ht (by omega)
    exact Int.mul_le_mul_of_nonneg_right hsq hwi
  · simp only [Int.mul_zero]
    exact Int.mul_nonneg (sq_nonneg z) hwi

theorem chebyshev_aux_list (t μ Ω : Int) (xs : List (Int × Int))
    (ht : 0 ≤ t) (hnn : ∀ p ∈ xs, 0 ≤ p.2) :
    sq t * chebTailList t μ Ω xs ≤ chebRhsList μ Ω xs := by
  induction xs with
  | nil =>
      simp [chebTailList, chebRhsList]
  | cons p rest ih =>
      obtain ⟨xi, wi⟩ := p
      have hwi : 0 ≤ wi := hnn (xi, wi) (by simp)
      have hrest : ∀ q ∈ rest, 0 ≤ q.2 := fun q hq => hnn q (by simp [hq])
      have hhead := cheb_term_le t (Ω * xi - μ) wi ht hwi
      have htail := ih hrest
      simp only [chebTailList, chebRhsList, Int.mul_add]
      exact Int.add_le_add hhead htail

theorem chebyshev_inequality_list (t : Int) (xs : List (Int × Int))
    (ht : 0 ≤ t) (hnn : ∀ p ∈ xs, 0 ≤ p.2) :
    sq t * chebTailList t (expNumList xs) (omegaList xs) xs ≤
      chebRhsList (expNumList xs) (omegaList xs) xs :=
  chebyshev_aux_list t (expNumList xs) (omegaList xs) xs ht hnn

def dtbr4ToList (x w : DTBR4) : List (Int × Int) :=
  [(x.w0, w.w0), (x.w1, w.w1), (x.w2, w.w2), (x.w3, w.w3)]

theorem omegaList_dtbr4 (x w : DTBR4) :
    omegaList (dtbr4ToList x w) = AdapterProbability.omega w := by
  simp [omegaList, dtbr4ToList, AdapterProbability.omega]
  omega

theorem expNumList_dtbr4 (x w : DTBR4) :
    expNumList (dtbr4ToList x w) = expNum x w := by
  simp [expNumList, dtbr4ToList, expNum]
  omega

theorem chebTailList_dtbr4 (t μ Ω : Int) (x w : DTBR4) :
    chebTailList t μ Ω (dtbr4ToList x w) = chebTail t μ Ω x w := by
  simp [chebTailList, dtbr4ToList, chebTail]
  omega

theorem chebRhsList_dtbr4 (μ Ω : Int) (x w : DTBR4) :
    chebRhsList μ Ω (dtbr4ToList x w) = chebRhs μ Ω x w := by
  simp [chebRhsList, dtbr4ToList, chebRhs]
  omega

-- Recover 4-lane DTBR4 Chebyshev directly from the universal finite-list theorem!
theorem chebyshev_dtbr4_via_list (t : Int) (x w : DTBR4)
    (ht : 0 ≤ t)
    (hw0 : 0 ≤ w.w0) (hw1 : 0 ≤ w.w1) (hw2 : 0 ≤ w.w2) (hw3 : 0 ≤ w.w3) :
    let Ω := AdapterProbability.omega w
    let μ := expNum x w
    sq t * chebTail t μ Ω x w ≤ chebRhs μ Ω x w := by
  intro Ω μ
  have hnn : ∀ p ∈ dtbr4ToList x w, 0 ≤ p.2 := by
    intro p hp
    simp only [dtbr4ToList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have h := chebyshev_inequality_list t (dtbr4ToList x w) ht hnn
  rw [omegaList_dtbr4, expNumList_dtbr4, chebTailList_dtbr4, chebRhsList_dtbr4] at h
  exact h

-- Negative control: negative weight breaks finite-list Chebyshev!
theorem chebyshev_list_fails_neg_weight :
    let xs : List (Int × Int) := [(0, -2), (1, -2)]
    ¬ (sq 1 * chebTailList 1 (expNumList xs) (omegaList xs) xs ≤
       chebRhsList (expNumList xs) (omegaList xs) xs) := by
  decide

end AdapterChebyshevList
