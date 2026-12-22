import DTBRCore
import AdapterProbability
import AdapterChebyshevList

/-!
# AdapterProbabilityList — Universal Finite-List Markov & Variance Non-Negativity

Literally `import`s `DTBRCore`, `AdapterProbability`, and `AdapterChebyshevList`.
Unifies cleared-denominator **Markov inequality** and **exact Lagrange variance non-negativity**
onto the same `List (Int × Int)` carrier as `AdapterChebyshevList`, and recovers the 4-lane
`DTBR4` Markov theorem directly as an instance.
Zero floats, zero Mathlib, zero `sorry`, zero warnings.
-/

namespace AdapterProbabilityList

open DTBRCore AdapterProbability AdapterChebyshevList

def expSqNumList : List (Int × Int) → Int
  | [] => 0
  | (xi, wi) :: xs => xi * xi * wi + expSqNumList xs

def tailMassList (a : Int) : List (Int × Int) → Int
  | [] => 0
  | (xi, wi) :: xs => (if a ≤ xi then wi else 0) + tailMassList a xs

theorem markov_term_le (a xi wi : Int) (hxi : 0 ≤ xi) (hwi : 0 ≤ wi) :
    a * (if a ≤ xi then wi else 0) ≤ xi * wi := by
  split
  · rename_i ha
    exact Int.mul_le_mul_of_nonneg_right ha hwi
  · simp only [Int.mul_zero]
    exact Int.mul_nonneg hxi hwi

theorem markov_inequality_list (a : Int) (xs : List (Int × Int))
    (hnn : ∀ p ∈ xs, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    a * tailMassList a xs ≤ expNumList xs := by
  induction xs with
  | nil => simp [tailMassList, expNumList]
  | cons p rest ih =>
      obtain ⟨xi, wi⟩ := p
      have hhead_p := hnn (xi, wi) (by simp)
      have hrest : ∀ q ∈ rest, 0 ≤ q.1 ∧ 0 ≤ q.2 := fun q hq => hnn q (by simp [hq])
      simp only [tailMassList, expNumList, Int.mul_add]
      exact Int.add_le_add (markov_term_le a xi wi hhead_p.1 hhead_p.2) (ih hrest)

theorem variance_nonneg_list (xs : List (Int × Int))
    (hnn : ∀ p ∈ xs, 0 ≤ p.2) :
    0 ≤ omegaList xs * expSqNumList xs - expNumList xs * expNumList xs := by
  -- Helper: Cauchy-Schwarz on a single cross-term list vs head (x0, w0)
  have cross_nonneg : ∀ (x0 w0 : Int) (rest : List (Int × Int)),
      0 ≤ w0 → (∀ q ∈ rest, 0 ≤ q.2) →
      0 ≤ w0 * expSqNumList rest + omegaList rest * (x0 * x0 * w0) - 2 * (x0 * w0) * expNumList rest := by
    intro x0 w0 rest hw0 hr
    induction rest with
    | nil => simp [expSqNumList, omegaList, expNumList]
    | cons q qs ih =>
        obtain ⟨xq, wq⟩ := q
        have hwq : 0 ≤ wq := hr (xq, wq) (by simp)
        have hqs : ∀ r ∈ qs, 0 ≤ r.2 := fun r hmem => hr r (by simp [hmem])
        have hih := ih hqs
        have hsq : 0 ≤ (x0 - xq) * (x0 - xq) := by
          by_cases h : 0 ≤ x0 - xq
          · exact Int.mul_nonneg h h
          · have hn : 0 ≤ -(x0 - xq) := by omega
            have := Int.mul_nonneg hn hn
            grind
        have hpair : 0 ≤ w0 * wq * ((x0 - xq) * (x0 - xq)) :=
          Int.mul_nonneg (Int.mul_nonneg hw0 hwq) hsq
        simp only [expSqNumList, omegaList, expNumList]
        grind
  induction xs with
  | nil => simp [omegaList, expSqNumList, expNumList]
  | cons p rest ih =>
      obtain ⟨x0, w0⟩ := p
      have hw0 : 0 ≤ w0 := hnn (x0, w0) (by simp)
      have hr : ∀ q ∈ rest, 0 ≤ q.2 := fun q hq => hnn q (by simp [hq])
      have hih := ih hr
      have hc := cross_nonneg x0 w0 rest hw0 hr
      simp only [omegaList, expSqNumList, expNumList]
      grind

-- Recover 4-lane DTBR4 Markov directly from the universal List theorem!
theorem tailMassList_dtbr4 (a : Int) (x w : DTBR4) :
    tailMassList a (dtbr4ToList x w) = tailMass a x w := by
  simp [tailMassList, dtbr4ToList, tailMass]
  omega

theorem markov_dtbr4_via_list (a : Int) (x w : DTBR4)
    (hx0 : 0 ≤ x.w0) (hx1 : 0 ≤ x.w1) (hx2 : 0 ≤ x.w2) (hx3 : 0 ≤ x.w3)
    (hw0 : 0 ≤ w.w0) (hw1 : 0 ≤ w.w1) (hw2 : 0 ≤ w.w2) (hw3 : 0 ≤ w.w3) :
    a * tailMass a x w ≤ expNum x w := by
  have hnn : ∀ p ∈ dtbr4ToList x w, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    intro p hp
    simp only [dtbr4ToList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  have h := markov_inequality_list a (dtbr4ToList x w) hnn
  rw [tailMassList_dtbr4, expNumList_dtbr4] at h
  exact h

-- Negative control: negative weight breaks finite-list Markov!
theorem markov_list_fails_neg_weight :
    let xs : List (Int × Int) := [(2, -1)]
    ¬ (1 * tailMassList 1 xs ≤ expNumList xs) := by
  decide

def probListStratum : VerifiedStratum where
  name := "finite_list_markov_variance"
  α := Int
  op := fun w => if 0 ≤ w then w else -w
  inv := fun w => 0 ≤ w
  preserves := fun w _ => by split <;> omega
  negWitness := -1
  negBreaks := by decide

end AdapterProbabilityList
