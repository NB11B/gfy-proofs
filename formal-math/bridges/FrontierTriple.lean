import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.NewtonCompleteSymmetric
import GaussianModel.Foundations.SlidingFunctions.EllipticCurves.MatrixSymmetricPowers
import FanForestKnowsAt

/-!
# Frontier row 1: T (tripling) and gln's symmetric powers

The bridge runs through §A.2 of the paper ("Counting shapes is not counting paths"):

  F(u) = 1 + u ( (F(u)² + F(u²))/2 + (F(u)³ + 3 F(u) F(u²) + 2 F(u³))/6 )

gln side (imported, unmodified):
* 'AutomorphicGLn.Family.Orthogonal.complete v j', the complete homogeneous symmetric
  polynomial of degree j in the formal power sums at a place v. In gln it is the
  polynomial whose Hecke action is the operator heckeT v j.
* 'AutomorphicGLn.Statement.powerSums', power sums of a multiset of Satake parameters.
* 'GaussianFoundations.SlidingFunctions.Elliptic.sym n', the n-th symmetric power of a
  2×2 matrix, with 'trace_sym'.

Created here: the identification of fan arity with symmetric degree, the Burnside count
of unordered pairs and triples, and the restatement of the recurrence.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace FrontierTriple

open Finset
open AutomorphicGLn.Family.Orthogonal (complete powerSum smul_complete complete_zero powerSum_zero IsNewton)
open AutomorphicGLn.Statement (Place Power powerSums)
open GaussianFoundations.SlidingFunctions.Elliptic (sym trace_sym)
open ShortestRouteBridge (Split Word gain leaves greedy allD nD nT halfCeil)
open FanForestKnowsAt (arity)

/-! ## 1. The two terms of the paper's recurrence -/

section Terms
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- §A.2 pair term: (p₁² + p₂)/2. -/
noncomputable def pairTerm (p₁ p₂ : R) : R := algebraMap ℂ R 2⁻¹ * (p₁ ^ 2 + p₂)

/-- §A.2 triple term: (p₁³ + 3 p₁ p₂ + 2 p₃)/6. -/
noncomputable def tripleTerm (p₁ p₂ p₃ : R) : R := algebraMap ℂ R 6⁻¹ * (p₁ ^ 3 + 3 * p₁ * p₂ + 2 * p₃)

/-- The term belonging to a split of the given kind. -/
noncomputable def term (p : ℕ → R) : Split → R
  | .D => pairTerm (p 1) (p 2)
  | .T => tripleTerm (p 1) (p 2) (p 3)

theorem mul_inv_cancel' {n : ℕ} (hn : n ≠ 0) (x : R) : (n : R) * (algebraMap ℂ R (n : ℂ)⁻¹ * x) = x := by
  rw [← mul_assoc, ← map_natCast (algebraMap ℂ R), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), map_one, one_mul]

theorem two_mul_pairTerm (p₁ p₂ : R) : 2 * pairTerm p₁ p₂ = p₁ ^ 2 + p₂ := by
  simpa [pairTerm] using mul_inv_cancel' (n := 2) (by norm_num) (p₁ ^ 2 + p₂)

theorem six_mul_tripleTerm (p₁ p₂ p₃ : R) : 6 * tripleTerm p₁ p₂ p₃ = p₁ ^ 3 + 3 * p₁ * p₂ + 2 * p₃ := by
  simpa [tripleTerm] using mul_inv_cancel' (n := 6) (by norm_num) (p₁ ^ 3 + 3 * p₁ * p₂ + 2 * p₃)

theorem eq_of_nat_mul_eq {n : ℕ} (hn : n ≠ 0) {x y : R} (h : (n : R) * x = n * y) : x = y := by
  have := congrArg (algebraMap ℂ R (n : ℂ)⁻¹ * ·) h
  rwa [mul_left_comm, mul_inv_cancel' hn, mul_left_comm, mul_inv_cancel' hn] at this

end Terms

/-! ## 2. gln's complete symmetric polynomials are these terms -/

section Gln
variable {k : Type} [Field k] (v : Place k)

/-- Places exist over ℚ, so the statements quantified over v are not vacuous. -/
theorem nonempty_place : Nonempty (Place ℚ) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (α := NumberField.RingOfIntegers ℚ)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField ℚ)⟩⟩

theorem complete_one : complete v 1 = powerSum v 1 := by
  simpa [sum_range_succ] using smul_complete v 1

theorem complete_two : complete v 2 = pairTerm (powerSum v 1) (powerSum v 2) := by
  refine eq_of_nat_mul_eq (n := 2) (by norm_num) ?_
  have h := smul_complete v 2
  simp only [sum_range_succ, range_zero, sum_empty, Nat.reduceSub, powerSum_zero, complete_one, complete_zero,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at h
  rw [h]; push_cast; rw [two_mul_pairTerm]; ring

theorem complete_three : complete v 3 = tripleTerm (powerSum v 1) (powerSum v 2) (powerSum v 3) := by
  refine eq_of_nat_mul_eq (n := 6) (by norm_num) ?_
  have h := smul_complete v 3
  simp only [sum_range_succ, range_zero, sum_empty, Nat.reduceSub, powerSum_zero, complete_one, complete_two,
    complete_zero, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at h
  push_cast at h ⊢
  rw [six_mul_tripleTerm]
  linear_combination 2 * h + powerSum v 1 * two_mul_pairTerm (powerSum v 1) (powerSum v 2)

/-- Fan arity a (2 for D, 3 for T) corresponds to gln's symmetric degree a. -/
theorem complete_arity (s : Split) : complete v (arity s) = term (powerSum v) s := by
  cases s
  · exact complete_two v
  · exact complete_three v

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Substitute p j for gln's j-th power sum. -/
noncomputable def evalPow (p : ℕ → R) : AutomorphicGLn.Converse.Poly k →ₐ[ℂ] R := MvPolynomial.aeval fun x : Power k => p x.2

theorem evalPow_powerSum (p : ℕ → R) {j : ℕ} (hj : 0 < j) : evalPow p (powerSum v j) = p j := by
  simp [evalPow, powerSum, hj]

theorem eval_complete_arity (p : ℕ → R) (s : Split) : evalPow p (complete v (arity s)) = term p s := by
  rw [complete_arity]
  cases s <;> simp [term, pairTerm, tripleTerm, evalPow_powerSum, map_ofNat]

end Gln

/-! ## 3. Unordered pairs and triples, counted by Burnside's lemma -/

section Count
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def m2 (t : ι × ι) : Multiset ι := t.1 ::ₘ t.2 ::ₘ 0
def m3 (t : ι × ι × ι) : Multiset ι := t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0
def wt (w : ι → R) (m : Multiset ι) : R := (m.map w).prod

/-- Number of permutations of the two slots fixing t. -/
def fix2 (t : ι × ι) : ℕ := 1 + if t.1 = t.2 then 1 else 0
/-- Number of permutations of the three slots fixing t. -/
def fix3 (t : ι × ι × ι) : ℕ :=
  1 + (if t.1 = t.2.1 then 1 else 0) + (if t.1 = t.2.2 then 1 else 0) + (if t.2.1 = t.2.2 then 1 else 0)
    + (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then 2 else 0)

theorem orbit_stab {O : Type*} [Fintype O] [DecidableEq O] (q : O → Multiset ι) (c : O → ℕ) (N : ℕ)
    (h : ∀ t, ∑ s ∈ univ.filter (fun s => q s = q t), c s = N) (W : Multiset ι → R) :
    (N : R) * ∑ m ∈ univ.image q, W m = ∑ t, (c t : R) * W (q t) := by
  rw [mul_sum, ← sum_fiberwise_of_maps_to (g := q) (t := univ.image q) (fun t _ => mem_image_of_mem q (mem_univ t))]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨t, -, rfl⟩ := mem_image.1 hm
  rw [← h t, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]

theorem m2_eq (s t : ι × ι) : m2 s = m2 t ↔ s = t ∨ s = t.swap := by
  obtain ⟨a, b⟩ := s; obtain ⟨c, d⟩ := t
  simp only [m2, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · intro h
    have := congrArg (Multiset.count a) h
    have h2 := congrArg (Multiset.count b) h
    simp only [Multiset.count_cons, Multiset.count_zero] at this h2
    by_cases h1 : a = c <;> by_cases h3 : a = d <;> by_cases h4 : b = c <;> by_cases h5 : b = d <;> by_cases h6 : a = b <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.cons_swap a b 0

theorem fiber2 (t : ι × ι) : ∑ s ∈ univ.filter (fun s => m2 s = m2 t), fix2 s = 2 := by
  have : univ.filter (fun s => m2 s = m2 t) = {t, t.swap} := by ext s; simp [m2_eq]
  rw [this]
  obtain ⟨a, b⟩ := t
  by_cases h : a = b
  · subst h; simp [fix2]
  · rw [sum_pair (by simp [h])]; simp [fix2, h, Ne.symm h]

def orb3 (t : ι × ι × ι) : Finset (ι × ι × ι) :=
  let (a, b, c) := t
  {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}

theorem m3_eq (s t : ι × ι × ι) : m3 s = m3 t ↔ s ∈ orb3 t := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨x, y, z⟩ := t
  simp only [orb3, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have ha : a = x ∨ a = y ∨ a = z := by
      have : a ∈ m3 (x, y, z) := h ▸ (by simp [m3])
      simpa [m3] using this
    simp only [m3] at h
    rcases ha with rfl | rfl | rfl
    · rw [Multiset.cons_inj_right] at h
      have := (m2_eq (b, c) (y, z)).1 h
      simp at this; tauto
    · rw [Multiset.cons_swap x a, Multiset.cons_inj_right] at h
      have := (m2_eq (b, c) (x, z)).1 h
      simp at this; tauto
    · rw [show x ::ₘ y ::ₘ a ::ₘ 0 = a ::ₘ x ::ₘ y ::ₘ 0 by rw [Multiset.cons_swap y a, Multiset.cons_swap x a], Multiset.cons_inj_right] at h
      have := (m2_eq (b, c) (x, y)).1 h
      simp at this; tauto
  · simp only [m3]
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · rw [Multiset.cons_swap b c]
    · rw [Multiset.cons_swap a b]
    · rw [Multiset.cons_swap b c, Multiset.cons_swap a c]
    · rw [Multiset.cons_swap a b, Multiset.cons_swap a c]
    · rw [Multiset.cons_swap a b, Multiset.cons_swap a c, Multiset.cons_swap b c]

theorem fiber3 (t : ι × ι × ι) : ∑ s ∈ univ.filter (fun s => m3 s = m3 t), fix3 s = 6 := by
  have : univ.filter (fun s => m3 s = m3 t) = orb3 t := by ext s; simp [m3_eq]
  rw [this]
  obtain ⟨a, b, c⟩ := t
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : b = c
  all_goals subst_vars
  all_goals simp [orb3, fix3, *]
  all_goals simp_all [eq_comm]

def ps (w : ι → R) (j : ℕ) : R := ∑ i, w i ^ j

theorem sum_fix2 (w : ι → R) : ∑ t, (fix2 t : R) * wt w (m2 t) = ps w 1 ^ 2 + ps w 2 := by
  simp only [Fintype.sum_prod_type, fix2, wt, m2, ps, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_zero, Multiset.prod_zero, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ite, Nat.cast_zero, add_mul, one_mul,
    sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, pow_one, sq, sum_mul_sum]

theorem sum_fix3 (w : ι → R) : ∑ t, (fix3 t : R) * wt w (m3 t) = ps w 1 ^ 3 + 3 * ps w 1 * ps w 2 + 2 * ps w 3 := by
  have e : ∀ a b c : ι, (fix3 (a, b, c) : R) * wt w (m3 (a, b, c)) =
      w a * w b * w c + (if a = b then w a ^ 2 * w c else 0) + (if a = c then w a ^ 2 * w b else 0)
      + (if b = c then w a * w b ^ 2 else 0) + (if a = b then (if b = c then 2 * w a ^ 3 else 0) else 0) := by
    intro a b c
    simp only [fix3, wt, m3, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_zero, Multiset.prod_zero, mul_one]
    by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : b = c
    all_goals subst_vars
    all_goals simp [*]
    all_goals ring
  simp only [Fintype.sum_prod_type, e, sum_add_distrib, ps, pow_one]
  have s1 : ∑ a : ι, ∑ b : ι, ∑ c : ι, w a * w b * w c = (∑ i, w i) ^ 3 := by
    simp only [← mul_sum, ← sum_mul]; ring
  have s2 : ∑ a : ι, ∑ b : ι, ∑ c : ι, (if a = b then w a ^ 2 * w c else 0) = (∑ i, w i ^ 2) * ∑ i, w i := by
    rw [sum_mul_sum]; simp
  have s2' : ∑ a : ι, ∑ b : ι, ∑ c : ι, (if a = c then w a ^ 2 * w b else 0) = (∑ i, w i ^ 2) * ∑ i, w i := by
    rw [sum_mul_sum]; simp
  have s3 : ∑ a : ι, ∑ b : ι, ∑ c : ι, (if b = c then w a * w b ^ 2 else 0) = (∑ i, w i) * ∑ i, w i ^ 2 := by
    rw [sum_mul_sum]; simp
  have s4 : ∑ a : ι, ∑ b : ι, ∑ c : ι, (if a = b then (if b = c then 2 * w a ^ 3 else 0) else 0) = 2 * ∑ i, w i ^ 3 := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]; simp
  rw [s1, s2, s2', s3, s4]; ring

/-- All unordered pairs drawn (with repetition) from ι. -/
def pairs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Multiset ι) := univ.image m2
/-- All unordered triples drawn (with repetition) from ι. -/
def triples (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Multiset ι) := univ.image m3

theorem mem_pairs (m : Multiset ι) : m ∈ pairs ι ↔ m.card = 2 := by
  simp only [pairs, mem_image, mem_univ, true_and]
  refine ⟨by rintro ⟨t, rfl⟩; simp [m2], fun h => ?_⟩
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h
  exact ⟨(a, b), rfl⟩

theorem mem_triples (m : Multiset ι) : m ∈ triples ι ↔ m.card = 3 := by
  simp only [triples, mem_image, mem_univ, true_and]
  refine ⟨by rintro ⟨t, rfl⟩; simp [m3], fun h => ?_⟩
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 h
  exact ⟨(a, b, c), rfl⟩

/-- The unordered cohorts available to a split of kind s. -/
def cohorts (ι : Type*) [Fintype ι] [DecidableEq ι] : Split → Finset (Multiset ι)
  | .D => pairs ι
  | .T => triples ι

theorem mem_cohorts (s : Split) (m : Multiset ι) : m ∈ cohorts ι s ↔ m.card = arity s := by
  cases s
  · exact mem_pairs m
  · exact mem_triples m

variable [Algebra ℂ R]

/-- The weighted count of unordered cohorts of arity s is the paper's term. -/
theorem sum_cohorts (w : ι → R) (s : Split) : ∑ m ∈ cohorts ι s, wt w m = term (ps w) s := by
  cases s
  · refine eq_of_nat_mul_eq (n := 2) (by norm_num) ?_
    rw [cohorts, pairs, orbit_stab m2 fix2 2 fiber2, sum_fix2, term]; push_cast; rw [two_mul_pairTerm]
  · refine eq_of_nat_mul_eq (n := 6) (by norm_num) ?_
    rw [cohorts, triples, orbit_stab m3 fix3 6 fiber3, sum_fix3, term]; push_cast; rw [six_mul_tripleTerm]

/-- Main bridge: gln's complete symmetric polynomial of degree 'arity s', evaluated at the
power sums of any finite weighted family, is the weighted count of unordered cohorts. -/
theorem complete_eq_sum_cohorts {k : Type} [Field k] (v : Place k) (w : ι → R) (s : Split) :
    evalPow (ps w) (complete v (arity s)) = ∑ m ∈ cohorts ι s, wt w m := by
  rw [eval_complete_arity, sum_cohorts]

end Count

/-! ## 4. The recurrence of §A.2 in gln's terms -/

section Recurrence
open PowerSeries

/-- p j = F(u^j). -/
noncomputable def adams (F : ℂ⟦X⟧) (j : ℕ) : ℂ⟦X⟧ := if h : j = 0 then 0 else expand j h F

/-- The paper's equation, transcribed. -/
def PaperRecurrence (F : ℂ⟦X⟧) : Prop :=
  F = 1 + X * (algebraMap ℂ ℂ⟦X⟧ 2⁻¹ * (F ^ 2 + adams F 2) + algebraMap ℂ ℂ⟦X⟧ 6⁻¹ * (F ^ 3 + 3 * F * adams F 2 + 2 * adams F 3))

/-- The same equation written with gln's polynomials. -/
def GlnRecurrence {k : Type} [Field k] (v : Place k) (F : ℂ⟦X⟧) : Prop :=
  F = 1 + X * (evalPow (adams F) (complete v 2) + evalPow (adams F) (complete v 3))

theorem adams_one (F : ℂ⟦X⟧) : adams F 1 = F := by
  ext n; simp [adams]

theorem recurrence_iff {k : Type} [Field k] (v : Place k) (F : ℂ⟦X⟧) :
    PaperRecurrence F ↔ GlnRecurrence v F := by
  have h2 : evalPow (adams F) (complete v 2) = term (adams F) .D := eval_complete_arity v _ .D
  have h3 : evalPow (adams F) (complete v 3) = term (adams F) .T := eval_complete_arity v _ .T
  simp only [PaperRecurrence, GlnRecurrence, h2, h3, term, pairTerm, tripleTerm, adams_one]

end Recurrence

/-! ### Coefficient check against the paper's 987 -/

/-- Coefficient n of the product of two truncated series. -/
def convAt (f g : ℕ → ℕ) (n : ℕ) : ℕ := ((List.range (n + 1)).map fun i => f i * g (n - i)).sum
def subAt (f : ℕ → ℕ) (j n : ℕ) : ℕ := if n % j = 0 then f (n / j) else 0

/-- Integer form of the recurrence: the coefficients 0..n-1, newest last. -/
def coeffsUpTo : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := coeffsUpTo n
    let f := fun i => L.getD i 0
    let f2 := convAt f f
    L ++ [(f2 n + subAt f 2 n) / 2 + (convAt f f2 n + 3 * convAt f (subAt f 2) n + 2 * subAt f 3 n) / 6]

/-- §A.2: 987 unordered D/T trees through event depth six, including the seed. -/
theorem count_987 : (coeffsUpTo 6).sum = 987 := by decide

/-! ## 5. Satake parameters and the symmetric-power matrix -/

theorem powerSums_eq_ps {k ι : Type} [Field k] [Fintype ι] (v : Place k) (α : ι → ℂ) (j : ℕ+) :
    powerSums (fun _ => (univ.val.map α)) (v, j) = ps α j := by
  simp [powerSums, ps, Multiset.map_map, Finset.sum_map_val]

/-- On Satake parameters, gln's own evaluation of 'complete' counts unordered cohorts of parameters. -/
theorem satake_complete_eq_sum_cohorts {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    (v : Place k) (α : ι → ℂ) (s : Split) :
    MvPolynomial.aeval (powerSums fun _ => univ.val.map α) (complete v (arity s)) =
      ∑ m ∈ cohorts ι s, wt α m := by
  have : (MvPolynomial.aeval (powerSums (k := k) fun _ => univ.val.map α)) = evalPow (ps α) := by
    unfold evalPow; congr 1; funext x; exact powerSums_eq_ps x.1 α x.2
  rw [this, complete_eq_sum_cohorts]

/-- The trace of gln's symmetric square / cube of a 2×2 matrix is the paper's pair / triple term. -/
theorem trace_sym_eq_term {A : Matrix (Fin 2) (Fin 2) ℂ} {α β : ℂ}
    (t : A.trace = α + β) (d : A.det = α * β) (s : Split) :
    (sym (arity s) A).trace = term (fun j => α ^ j + β ^ j) s := by
  rw [trace_sym t d]
  cases s
  · refine eq_of_nat_mul_eq (n := 2) (by norm_num) ?_
    rw [term]; push_cast; rw [two_mul_pairTerm]
    change 2 * ∑ i : Fin 3, α ^ (2 - (i : ℕ)) * β ^ (i : ℕ) = _
    simp [Fin.sum_univ_three]; ring
  · refine eq_of_nat_mul_eq (n := 6) (by norm_num) ?_
    rw [term]; push_cast; rw [six_mul_tripleTerm]
    change 6 * ∑ i : Fin 4, α ^ (3 - (i : ℕ)) * β ^ (i : ℕ) = _
    simp [Fin.sum_univ_four]; ring

/-- Hence the trace of sym^a is the weighted count of unordered a-cohorts over two children types. -/
theorem trace_sym_eq_sum_cohorts {A : Matrix (Fin 2) (Fin 2) ℂ} {α β : ℂ}
    (t : A.trace = α + β) (d : A.det = α * β) (s : Split) :
    (sym (arity s) A).trace = ∑ m ∈ cohorts (Fin 2) s, wt ![α, β] m := by
  have : ps ![α, β] = fun j => α ^ j + β ^ j := by funext j; simp [ps, Fin.sum_univ_two]
  rw [trace_sym_eq_term t d, sum_cohorts, this]

/-! ## 6. Where the two sides part -/

/-- The arity of a fan is its leaf gain plus one. -/
theorem arity_eq_gain_succ (s : Split) : arity s = s.gain + 1 := by cases s <;> rfl

/-- Dimension of sym^a on r letters, i.e. the number of unordered a-cohorts. -/
theorem card_cohorts {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Split) :
    ((cohorts ι s).card : ℂ) = term (fun _ => (Fintype.card ι : ℂ)) s := by
  have := sum_cohorts (fun _ : ι => (1 : ℂ)) s
  have h1 : ps (fun _ : ι => (1 : ℂ)) = fun _ => (Fintype.card ι : ℂ) := by funext j; simp [ps]
  have h2 : ∀ m : Multiset ι, wt (fun _ => (1 : ℂ)) m = 1 := fun m => by simp [wt]
  simpa [h1, h2] using this

/-- Separation 1: the "three" of T is a degree, not a dimension. On GL(2) the
three-dimensional symmetric power is sym², the partner of D; sym³, the partner of T, has
dimension four. -/
theorem degree_not_dimension :
    (cohorts (Fin 2) .D).card = 3 ∧ (cohorts (Fin 2) .T).card = 4 ∧ arity .T = 3 := by decide

/-- Separation 2: gln's family has every degree; the paper's fans have only two. -/
theorem no_fan_of_degree (j : ℕ) (hj : j ≠ 2 ∧ j ≠ 3) : ¬ ∃ s : Split, arity s = j := by
  rintro ⟨s, rfl⟩; cases s <;> simp [arity] at hj

/-- Separation 3 (§A.2, "Counting shapes is not counting paths"): the shared identity counts
unordered shapes. Theorem 1 counts events along a word. With three events there are more
unordered shapes (14) than D/T words (8). -/
theorem shapes_exceed_words : (coeffsUpTo 3).getD 3 0 = 14 ∧ 2 ^ 3 < 14 := by decide

/-- Separation 4: minimality in Theorem 1 depends on the leaf gain, which the cohort count
ignores. DT and DD have the same number of events, but only DT is shortest for its count. -/
theorem minimality_needs_gain :
    ([.D, .T] : Word).length = ([.D, .D] : Word).length ∧
    ([.D, .T] : Word).length = halfCeil (gain [.D, .T]) ∧
    halfCeil (gain [.D, .D]) < ([.D, .D] : Word).length := by decide

/-- Separation 5 (§01): no rule that commutes with every relabelling of the three
children of a T fan can pick one child. -/
theorem no_equivariant_child (c : Fin 3) : ¬ ∀ σ : Equiv.Perm (Fin 3), σ c = c := by
  intro h
  have : ∀ c : Fin 3, ∃ d, d ≠ c := by decide
  obtain ⟨d, hd⟩ := this c
  exact hd (by simpa using h (Equiv.swap c d))

end FrontierTriple

#print axioms FrontierTriple.mul_inv_cancel'
#print axioms FrontierTriple.two_mul_pairTerm
#print axioms FrontierTriple.six_mul_tripleTerm
#print axioms FrontierTriple.eq_of_nat_mul_eq
#print axioms FrontierTriple.nonempty_place
#print axioms FrontierTriple.complete_one
#print axioms FrontierTriple.complete_two
#print axioms FrontierTriple.complete_three
#print axioms FrontierTriple.complete_arity
#print axioms FrontierTriple.evalPow_powerSum
#print axioms FrontierTriple.eval_complete_arity
#print axioms FrontierTriple.orbit_stab
#print axioms FrontierTriple.m2_eq
#print axioms FrontierTriple.fiber2
#print axioms FrontierTriple.m3_eq
#print axioms FrontierTriple.fiber3
#print axioms FrontierTriple.sum_fix2
#print axioms FrontierTriple.sum_fix3
#print axioms FrontierTriple.mem_pairs
#print axioms FrontierTriple.mem_triples
#print axioms FrontierTriple.mem_cohorts
#print axioms FrontierTriple.sum_cohorts
#print axioms FrontierTriple.complete_eq_sum_cohorts
#print axioms FrontierTriple.adams_one
#print axioms FrontierTriple.recurrence_iff
#print axioms FrontierTriple.count_987
#print axioms FrontierTriple.powerSums_eq_ps
#print axioms FrontierTriple.satake_complete_eq_sum_cohorts
#print axioms FrontierTriple.trace_sym_eq_term
#print axioms FrontierTriple.trace_sym_eq_sum_cohorts
#print axioms FrontierTriple.arity_eq_gain_succ
#print axioms FrontierTriple.card_cohorts
#print axioms FrontierTriple.degree_not_dimension
#print axioms FrontierTriple.no_fan_of_degree
#print axioms FrontierTriple.shapes_exceed_words
#print axioms FrontierTriple.minimality_needs_gain
#print axioms FrontierTriple.no_equivariant_child
