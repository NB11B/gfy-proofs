import Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.SymmetricPowers
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.HeckeEigensystem
import FrontierTriple

/-!
# Frontier row 1b: T's two-leaf increment and gln's two-step recursion

Paper side: §02, Theorem 1. D adds one leaf, T adds two, and the shortest word adding m
leaves has ⌈m/2⌉ events.

gln side (imported, unmodified):
* 'FontaineMazurTheory.Local.Parameters.Symmetric.character t d', the recursion
  h₀ = 1, h₁ = t, h_{n+2} = t h_{n+1} − d h_n, with 'trace_matrix' identifying it with the
  trace of the n-th symmetric power of a 2×2 matrix.
* 'AutomorphicForm.satakePow', the same recursion for power sums (Lucas sequence).
* 'AutomorphicGLn.Family.Orthogonal.complete', through 'FrontierTriple'.

Created here: weighting each D by a and each T by b, and summing over all words of a
given gain. The paper states no such generating function.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace FrontierBIncrement

open Finset
open FontaineMazurTheory.Local.Parameters.Symmetric (character trace_matrix)
open ShortestRouteBridge (Split Word gain leaves greedy allD nD nT halfCeil gain_eq length_eq
  gain_greedy length_greedy gain_allD halfCeil_le_length dist dist_eq)

/-! ## 1. All words of a given gain -/

/-- Every D/T word that adds exactly m leaves. -/
def words : ℕ → List Word
  | 0 => [[]]
  | 1 => [[.D]]
  | m + 2 => (words (m + 1)).map (.D :: ·) ++ (words m).map (.T :: ·)

theorem words_add_two (m : ℕ) :
    words (m + 2) = (words (m + 1)).map (.D :: ·) ++ (words m).map (.T :: ·) := by
  rw [words]

theorem mem_words (m : ℕ) (w : Word) : w ∈ words m ↔ gain w = m := by
  induction m using Nat.twoStepInduction generalizing w with
  | zero =>
    rcases w with _ | ⟨_ | _, w⟩ <;> simp [words, gain, Split.gain]
  | one =>
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, w⟩⟩ <;> simp [words, gain, Split.gain] <;> omega
  | more m ih ih' =>
    rw [words_add_two]
    rcases w with _ | ⟨_ | _, w⟩ <;> simp [ih, ih', gain, Split.gain] <;> omega

theorem nodup_words (m : ℕ) : (words m).Nodup := by
  induction m using Nat.twoStepInduction with
  | zero => simp [words]
  | one => simp [words]
  | more m ih ih' =>
    rw [words_add_two, List.nodup_append]
    refine ⟨ih'.map (fun _ _ h => (List.cons.inj h).2), ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    simp

/-! ## 2. The weighted count is gln's recursion -/

section Weighted
variable {R : Type} [CommRing R]

def stepWt (a b : R) : Split → R
  | .D => a
  | .T => b

/-- Weight of a word: a per D, b per T. -/
def wt (a b : R) (w : Word) : R := (w.map (stepWt a b)).prod

/-- Total weight of all words adding m leaves. -/
def total (a b : R) (m : ℕ) : R := ((words m).map (wt a b)).sum

theorem wt_cons (a b : R) (s : Split) (w : Word) : wt a b (s :: w) = stepWt a b s * wt a b w := by
  simp [wt]

theorem wt_eq (a b : R) (w : Word) : wt a b w = a ^ nD w * b ^ nT w := by
  induction w with
  | nil => simp [wt, nD, nT]
  | cons s w ih =>
    rw [wt_cons, ih]
    cases s <;> simp [stepWt, nD, nT, pow_succ] <;> ring

theorem total_cons (a b : R) (s : Split) (L : List Word) :
    ((L.map (s :: ·)).map (wt a b)).sum = stepWt a b s * (L.map (wt a b)).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  rfl

theorem total_zero (a b : R) : total a b 0 = 1 := by simp [total, words, wt]
theorem total_one (a b : R) : total a b 1 = a := by simp [total, words, wt, stepWt]

theorem total_add_two (a b : R) (m : ℕ) :
    total a b (m + 2) = a * total a b (m + 1) + b * total a b m := by
  rw [total, words_add_two, List.map_append, List.sum_append, total_cons, total_cons]
  rfl

/-- Main identity: gln's recursion 'character t d m' is the total weight of all D/T words
adding m leaves, with t per D and −d per T. -/
theorem character_eq_total (t d : R) (m : ℕ) : character t d m = total t (-d) m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [total_zero]; rfl
  | one => rw [total_one]; rfl
  | more m ih ih' => rw [total_add_two, ← ih, ← ih', character]; ring

theorem total_eq_character (a b : R) (m : ℕ) : total a b m = character a (-b) m := by
  rw [character_eq_total, neg_neg]

/-- With unit weights the recursion counts words: Fibonacci numbers. -/
theorem card_words (m : ℕ) : ((words m).length : ℤ) = character 1 (-1) m := by
  rw [character_eq_total, neg_neg]
  simp [total, show wt (1 : ℤ) 1 = fun _ => 1 from funext fun w => by simp [wt_eq]]

theorem card_words_fib (m : ℕ) : (words m).length = Nat.fib (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [words]
  | one => simp [words]
  | more m ih ih' =>
    rw [words_add_two, List.length_append, List.length_map, List.length_map, ih, ih',
      Nat.fib_add_two (n := m + 1), add_comm]

/-- gln's power-sum recursion is a difference of two word counts. -/
theorem satakePow_eq_total (s e : R) (m : ℕ) :
    AutomorphicForm.satakePow (m + 2) s e = total s (-e) (m + 2) - e * total s (-e) m := by
  have key : ∀ m, AutomorphicForm.satakePow (m + 2) s e = character s e (m + 2) - e * character s e m ∧
      AutomorphicForm.satakePow (m + 3) s e = character s e (m + 3) - e * character s e (m + 1) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp only [AutomorphicForm.satakePow, character]; ring
      · simp only [AutomorphicForm.satakePow, character]; ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [AutomorphicForm.satakePow_add_two (m + 2), ih.2, ih.1]
      change _ = (s * character s e (m + 3) - e * character s e (m + 2)) -
        e * (s * character s e (m + 1) - e * character s e m)
      ring
  rw [(key m).1, character_eq_total, character_eq_total]

/-- The trace of gln's m-th symmetric power of any 2×2 matrix is the weighted count of
words adding m leaves. -/
theorem trace_matrix_eq_total {k : Type} [Field k] (A : Matrix (Fin 2) (Fin 2) k) (m : ℕ) :
    (FontaineMazurTheory.Local.Parameters.Symmetric.matrix A m).trace = total A.trace (-A.det) m := by
  rw [trace_matrix, character_eq_total]

end Weighted

/-! ## 3. The same object as the earlier bridge -/

/-- Complete homogeneous sum of degree m in two letters. -/
def hsum (α β : ℂ) (m : ℕ) : ℂ := ∑ i ∈ range (m + 1), α ^ i * β ^ (m - i)

theorem hsum_succ (α β : ℂ) (m : ℕ) : hsum α β (m + 1) = β * hsum α β m + α ^ (m + 1) := by
  rw [hsum, sum_range_succ, hsum, mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hi)), pow_succ]; ring

theorem character_eq_hsum (α β : ℂ) (m : ℕ) : character (α + β) (α * β) m = hsum α β m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [character, hsum]
  | one => rw [hsum_succ]; simp [character, hsum]; ring
  | more m ih ih' =>
    rw [character, ih, ih', hsum_succ α β (m + 1), hsum_succ α β m]; ring

theorem isNewton_geom (α : ℂ) :
    AutomorphicGLn.Family.Orthogonal.IsNewton
      (PowerSeries.mk fun j => if j = 0 then 0 else α ^ j) (PowerSeries.mk fun j => α ^ j) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => PowerSeries.coeff i (PowerSeries.mk fun j => if j = 0 then 0 else α ^ j) *
      PowerSeries.coeff k (PowerSeries.mk fun j => α ^ j)), sum_range_succ']
  simp only [PowerSeries.coeff_mk, ite_true, zero_mul, add_zero, Nat.succ_ne_zero, ite_false]
  rw [sum_congr rfl (g := fun _ => α ^ j) fun i hi => by
    rw [← pow_add]; congr 1; have := mem_range.1 hi; omega]
  simp

open AutomorphicGLn.Statement (Place powerSums) in
/-- On two Satake parameters, gln's 'complete v m' (the object of the earlier bridge) obeys
the two-step recursion. -/
theorem complete_eq_character {k : Type} [Field k] (v : Place k) (α β : ℂ) (m : ℕ) :
    MvPolynomial.aeval (powerSums fun _ => ({α, β} : Multiset ℂ))
      (AutomorphicGLn.Family.Orthogonal.complete v m) = character (α + β) (α * β) m := by
  open AutomorphicGLn.Family.Orthogonal in
  have h := (isNewton_complete v).map
    (MvPolynomial.aeval (R := ℂ) (powerSums (k := k) fun _ => ({α, β} : Multiset ℂ))).toRingHom
  have h2 := (isNewton_geom α).mul (isNewton_geom β)
  have e := congrArg (PowerSeries.coeff m) (h.unique (Eq.subst
    (motive := fun x => AutomorphicGLn.Family.Orthogonal.IsNewton x _) ?_ h2))
  · rw [character_eq_hsum]
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at e
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => α ^ i * β ^ k)] at e
    exact e
  · ext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [AutomorphicGLn.Family.Orthogonal.powerSum, hj, hj.ne', powerSums]

open AutomorphicGLn.Statement (Place powerSums) in
/-- So the same gln polynomial that counted unordered cohorts by arity in 'FrontierTriple'
counts D/T words by leaf gain when evaluated on two Satake parameters. -/
theorem complete_eq_total {k : Type} [Field k] (v : Place k) (α β : ℂ) (m : ℕ) :
    MvPolynomial.aeval (powerSums fun _ => ({α, β} : Multiset ℂ))
      (AutomorphicGLn.Family.Orthogonal.complete v m) = total (α + β) (-(α * β)) m := by
  rw [complete_eq_character, character_eq_total]

/-! ## 4. Theorem 1 inside the recursion -/

/-- The min-plus (tropical) form of the same recursion: each step costs one event. -/
def shortest : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => 1 + min (shortest (m + 1)) (shortest m)

theorem shortest_eq (m : ℕ) : shortest m = halfCeil m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih ih' => rw [shortest, ih, ih']; unfold halfCeil; omega

/-- The tropical recursion computes the route distance of 'ShortestRoute'. -/
theorem shortest_eq_dist (m : ℕ) : shortest m = ShortestRouteBridge.dist 1 (m + 1) := by
  rw [shortest_eq, dist_eq (by omega), Nat.add_sub_cancel]

open Polynomial

/-- gln's recursion with both steps charged one factor X. -/
noncomputable def events (m : ℕ) : ℤ[X] := character X (-X) m

theorem coeff_events (m k : ℕ) :
    (events m).coeff k = ((words m).filter fun w => w.length = k).length := by
  have hw : ∀ w : Word, wt (X : ℤ[X]) X w = X ^ w.length := fun w => by
    rw [wt_eq, ← pow_add, length_eq]
  rw [events, character_eq_total, neg_neg, total]
  induction words m with
  | nil => simp
  | cons w L ih =>
    rw [List.map_cons, List.sum_cons, coeff_add, ih, hw, coeff_X_pow, List.filter_cons]
    by_cases h : w.length = k
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

/-- Theorem 1 read off gln's recursion: the lowest power of X in 'character X (−X) m'
is ⌈m/2⌉. -/
theorem events_order (m : ℕ) :
    (events m).coeff (halfCeil m) ≠ 0 ∧ ∀ k < halfCeil m, (events m).coeff k = 0 := by
  constructor
  · rw [coeff_events]
    have : greedy m ∈ (words m).filter fun w => w.length = halfCeil m := by
      simp [mem_words, gain_greedy, length_greedy]
    exact_mod_cast (List.length_pos_of_mem this).ne'
  · intro k hk
    rw [coeff_events]
    norm_cast
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro w hw
    have := halfCeil_le_length w
    rw [(mem_words m w).1 hw] at this
    simp; omega

/-- The degree is m, attained by D alone. -/
theorem events_natDegree (m : ℕ) : (events m).natDegree = m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_) ?_
  · rw [coeff_events]
    norm_cast
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro w hw
    have h1 := gain_eq w
    have h2 := length_eq w
    rw [(mem_words m w).1 hw] at h1
    simp; omega
  · rw [coeff_events]
    have : allD m ∈ (words m).filter fun w => w.length = m := by
      simp only [List.mem_filter, mem_words, gain_allD, true_and, decide_eq_true_eq]; simp [allD]
    exact_mod_cast (List.length_pos_of_mem this).ne'

/-- In the usual Chebyshev normalization 'character X 1 m', every exponent is the number
of D moves of some word of gain m. -/
theorem coeff_cheb_support (m k : ℕ) (h : (character (X : ℤ[X]) 1 m).coeff k ≠ 0) :
    ∃ w ∈ words m, nD w = k := by
  by_contra hn
  push Not at hn
  apply h
  rw [character_eq_total, total]
  have : ∀ L : List Word, (∀ w ∈ L, nD w ≠ k) → ((L.map (wt (X : ℤ[X]) (-1))).sum).coeff k = 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons w L ih =>
      rw [List.map_cons, List.sum_cons, coeff_add, ih fun w hw => hL w (by simp [hw]), wt_eq,
        show ((-1 : ℤ[X]) ^ nT w) = C ((-1) ^ nT w) by simp, mul_comm, coeff_C_mul_X_pow]
      simp [Ne.symm (hL w (by simp))]
  exact this _ hn

/-- For even m, the constant term of the Chebyshev form is the weight of Theorem 1's
all-T witness. -/
theorem cheb_const_even (q : ℕ) : (character (X : ℤ[X]) 1 (2 * q)).coeff 0 = (-1) ^ q := by
  induction q with
  | zero => simp [character]
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 2 by ring, character, pow_succ]
    simp [ih]

theorem greedy_counts (m : ℕ) : nD (greedy m) = m % 2 ∧ nT (greedy m) = m / 2 := by
  have h1 := gain_eq (greedy m)
  have h2 := length_eq (greedy m)
  rw [gain_greedy] at h1
  rw [length_greedy] at h2
  unfold halfCeil at h2
  omega

/-- Every exponent of the Chebyshev form is at least the number of D moves in Theorem 1's
witness, and has the same parity. -/
theorem cheb_support_parity (m k : ℕ) (h : (character (X : ℤ[X]) 1 m).coeff k ≠ 0) :
    nD (greedy m) ≤ k ∧ k % 2 = m % 2 := by
  obtain ⟨w, hw, rfl⟩ := coeff_cheb_support m k h
  have hg := gain_eq w
  have hw' := (mem_words m w).1 hw
  rw [(greedy_counts m).1]
  constructor <;> omega

/-! ## 5. Parity -/

/-- T preserves the parity of the leaf count; D flips it. -/
theorem parity_step (s : Split) (n : ℕ) :
    (s = .T → (n + s.gain) % 2 = n % 2) ∧ (s = .D → (n + s.gain) % 2 ≠ n % 2) := by
  cases s <;> simp [Split.gain]
  omega

theorem nD_parity (w : Word) : nD w % 2 = gain w % 2 := by
  have := gain_eq w; omega

/-- The same parity on gln's side: negating the one-step weight multiplies by (−1)^m. -/
theorem character_neg {R : Type} [CommRing R] (t d : R) (m : ℕ) :
    character (-t) d m = (-1) ^ m * character t d m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [character]
  | one => simp [character]
  | more m ih ih' => rw [character, character, ih, ih']; ring

/-- Without D only even gains are reachable. -/
theorem only_T_iff (m : ℕ) : (∃ w ∈ words m, nD w = 0) ↔ Even m := by
  constructor
  · rintro ⟨w, hw, hd⟩
    have := gain_eq w
    rw [(mem_words m w).1 hw] at this
    exact ⟨nT w, by omega⟩
  · rintro ⟨q, rfl⟩
    refine ⟨greedy (q + q), (mem_words _ _).2 (gain_greedy _), ?_⟩
    rw [(greedy_counts _).1]; omega

theorem character_zero_left {R : Type} [CommRing R] (d : R) (m : ℕ) :
    character 0 d m = if Even m then (-d) ^ (m / 2) else 0 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [character]
  | one => simp [character]
  | more m ih _ =>
    rw [character, ih, show (m + 2) / 2 = m / 2 + 1 by omega]
    have e : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
    by_cases h : Even m
    · rw [ite_eq_left h, ite_eq_left (e.2 h), pow_succ]; ring
    · rw [ite_eq_right h, ite_eq_right (mt e.1 h)]; ring

/-! ## 6. Where the two sides part -/

/-- Separation 1: in gln's recursion the two-step term is subtracted. With t = d = 1 the
value at m = 2 is 0, although two words add two leaves. -/
theorem cancellation : character (1 : ℤ) 1 2 = 0 ∧ (words 2).length = 2 := by decide

/-- Separation 2: with t = d = 1 (a pair of sixth roots of unity) the recursion stays
bounded, while the number of words grows without bound. -/
theorem bounded_vs_unbounded (m : ℕ) :
    |character (1 : ℤ) 1 m| ≤ 1 ∧ (m : ℤ) ≤ 2 * (words m).length := by
  have per : ∀ m, character (1 : ℤ) 1 (m + 6) = character 1 1 m := fun m => by
    simp only [character]; ring
  have per2 : ∀ m, |character (1 : ℤ) 1 m| ≤ 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases h : m < 6
      · interval_cases m <;> decide
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 6 := ⟨m - 6, by omega⟩
        rw [per]; exact ih j (by omega)
  refine ⟨per2 m, ?_⟩
  have : ∀ m, m ≤ 2 * (words m).length ∧ 1 ≤ (words m).length := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [words]
    | one => simp [words]
    | more m ih ih' =>
      rw [words_add_two, List.length_append, List.length_map, List.length_map]; omega
  exact_mod_cast (this m).1

/-- Separation 3: the two readings of gln's polynomials index differently. The earlier
bridge used degree 'arity s' = gain + 1 for one fan; this one uses degree m for a whole
word of gain m. -/
theorem two_indexings (s : Split) :
    FanForestKnowsAt.arity s = gain [s] + 1 ∧ [s] ∈ words s.gain := by
  cases s <;> simp [FanForestKnowsAt.arity, gain, Split.gain, mem_words]

/-- Separation 4: no single move adds three leaves, so a recursion with a three-step term
has no direct counterpart among D/T words. -/
theorem no_step_three (s : Split) : s.gain ≠ 3 := by cases s <;> decide

end FrontierBIncrement

#print axioms FrontierBIncrement.words_add_two
#print axioms FrontierBIncrement.mem_words
#print axioms FrontierBIncrement.nodup_words
#print axioms FrontierBIncrement.wt_cons
#print axioms FrontierBIncrement.wt_eq
#print axioms FrontierBIncrement.total_cons
#print axioms FrontierBIncrement.total_zero
#print axioms FrontierBIncrement.total_one
#print axioms FrontierBIncrement.total_add_two
#print axioms FrontierBIncrement.character_eq_total
#print axioms FrontierBIncrement.total_eq_character
#print axioms FrontierBIncrement.card_words
#print axioms FrontierBIncrement.card_words_fib
#print axioms FrontierBIncrement.satakePow_eq_total
#print axioms FrontierBIncrement.trace_matrix_eq_total
#print axioms FrontierBIncrement.hsum_succ
#print axioms FrontierBIncrement.character_eq_hsum
#print axioms FrontierBIncrement.isNewton_geom
#print axioms FrontierBIncrement.complete_eq_character
#print axioms FrontierBIncrement.complete_eq_total
#print axioms FrontierBIncrement.shortest_eq
#print axioms FrontierBIncrement.shortest_eq_dist
#print axioms FrontierBIncrement.coeff_events
#print axioms FrontierBIncrement.events_order
#print axioms FrontierBIncrement.events_natDegree
#print axioms FrontierBIncrement.coeff_cheb_support
#print axioms FrontierBIncrement.cheb_const_even
#print axioms FrontierBIncrement.greedy_counts
#print axioms FrontierBIncrement.cheb_support_parity
#print axioms FrontierBIncrement.parity_step
#print axioms FrontierBIncrement.nD_parity
#print axioms FrontierBIncrement.character_neg
#print axioms FrontierBIncrement.only_T_iff
#print axioms FrontierBIncrement.character_zero_left
#print axioms FrontierBIncrement.cancellation
#print axioms FrontierBIncrement.bounded_vs_unbounded
#print axioms FrontierBIncrement.two_indexings
#print axioms FrontierBIncrement.no_step_three
