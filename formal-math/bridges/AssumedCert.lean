import GaussianModel.TensorProducts.Polarisation.FormulaErrors
import ComparatorModel

/-!
# Certified bounds and gln's certificates

Paper: §09, §10, §A.3, §B. The enclosure and stopping loop come from ComparatorModel.lean.
gln, imported: GaussianTensorProducts.Polar.Certified and IsFormula
  (GaussianModel/TensorProducts/Polarisation/FormulaErrors.lean) and Sums
  (GaussianModel/TensorProducts/Polarisation/DominatedProducts.lean).
gln, not imported (closure 920): AbcNumberFields.EffectiveCertificate and exists_certAt in
  AbcConjecture/NumberFields/Foundations/UniformReduction.lean. EffShape copies its shape
  with the certificate predicate abstracted.

Modeling choices: the enclosure calculus, EffShape, the explicit degree 3(l+1) and the
reading of an error as a Sums term are ours.
-/

namespace AssumedCert

open ComparatorModel (width partialSum stopDegree exists_stop stop_iff width_one_le e_enclosure
  width_nonneg emit emit_certified)
open GaussianTensorProducts.Polar (Certified Sums)

/-! ## 1. An enclosure calculus -/

/-- The approximation a lies below x by at most w. -/
def Encl (x a w : ℝ) : Prop := 0 ≤ x - a ∧ x - a ≤ w

theorem encl_e (n : ℕ) : Encl (Real.exp 1) (partialSum 1 n) (width 1 n) := e_enclosure n

theorem Encl.nonneg {x a w : ℝ} (h : Encl x a w) : 0 ≤ w := h.1.trans h.2

theorem Encl.exact (x : ℝ) : Encl x x 0 := by simp [Encl]

theorem Encl.le {x a w w' : ℝ} (h : Encl x a w) (l : w ≤ w') : Encl x a w' := ⟨h.1, h.2.trans l⟩

theorem Encl.add {x a w y b w' : ℝ} (h : Encl x a w) (k : Encl y b w') :
    Encl (x + y) (a + b) (w + w') := ⟨by linarith [h.1, k.1], by linarith [h.2, k.2]⟩

theorem Encl.smul {x a w c : ℝ} (h : Encl x a w) (hc : 0 ≤ c) : Encl (c * x) (c * a) (c * w) := by
  rw [Encl, ← mul_sub]
  exact ⟨mul_nonneg hc h.1, mul_le_mul_of_nonneg_left h.2 hc⟩

theorem Encl.sum {A : Type} {s : Finset A} {x a : A → ℝ} {w : ℝ} (h : ∀ i ∈ s, Encl (x i) (a i) w) :
    Encl (∑ i ∈ s, x i) (∑ i ∈ s, a i) (s.card * w) := by
  rw [Encl, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i hi => (h i hi).1, ?_⟩
  simpa using Finset.sum_le_sum fun i hi => (h i hi).2

/-- §B: squaring a nonnegative enclosure keeps it an enclosure. -/
theorem Encl.sq {x a w : ℝ} (h : Encl x a w) (ha : 0 ≤ a) :
    Encl (x ^ 2) (a ^ 2) ((a + w) ^ 2 - a ^ 2) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> nlinarith

/-! ## 2. The same rules hold for gln's Certified -/

section Gln
variable {P : Type} [Grand.Limit.Divisors P] {G : Set P} {B K ϑ : P → ℝ} {Q Q' δ : ℝ}
  {F : Set ((P → ℝ) × (P → ℝ))} {m : ℕ} {f g : (P → ℝ) → (P → ℝ) → GaussianTensorProducts.Cls P}

theorem certified_rules (a : Certified G B K ϑ Q δ F m f) (b : Certified G B K ϑ Q' δ F m g) :
    0 ≤ Q ∧ (∀ Q'', Q ≤ Q'' → Certified G B K ϑ Q'' δ F m f) ∧
    Certified G B K ϑ (Q + Q') δ F m (fun W W' => f W W' + g W W') ∧
    ∀ c : ℂ, Certified G B K ϑ (max 1 ‖c‖ * Q) δ F m (fun W W' => c • f W W') :=
  ⟨a.1, fun _ l => Certified.le a l, Certified.add a b, fun c => Certified.smul a c⟩

end Gln

/-! ## 3. Separation: gln's budget has a floor of 1 -/

/-- In gln's Sums, any nonzero value costs at least 1. -/
theorem sums_floor {M : Type*} [CommRing M] [Algebra ℂ M] {S : Set M} {k : ℝ} {x : M}
    (h : Sums S k x) : x = 0 ∨ 1 ≤ k := by
  induction h with
  | zero => exact Or.inl rfl
  | of c _ => exact Or.inr (le_max_left _ _)
  | @add k l x y hk hl ihk ihl =>
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · left; simp [hx, hy]
      · right; linarith [ihl.resolve_left hy, hk.nonneg]
    · right; linarith [ihk.resolve_left hx, hl.nonneg]
  | le _ l ih => exact ih.imp id (l.trans' ·)

theorem sums_small {M : Type*} [CommRing M] [Algebra ℂ M] {S : Set M} {k : ℝ} {x : M}
    (hk : k < 1) (h : Sums S k x) : x = 0 := (sums_floor h).resolve_right (not_le.2 hk)

/-- The error of the enclosure for e is never zero. -/
theorem e_error_pos (n : ℕ) : 0 < Real.exp 1 - partialSum 1 n := by
  have h := (e_enclosure (n + 1)).1
  have ht : (0 : ℚ) < ComparatorModel.term 1 (n + 1) := by
    rw [ComparatorModel.term_eq]; positivity
  have ht' : (0 : ℝ) < ComparatorModel.term 1 (n + 1) := by exact_mod_cast ht
  rw [partialSum] at h
  push_cast at h
  linarith

/-- So from degree 1 on, the enclosure's width is below anything gln's Sums can charge
for that nonzero error. -/
theorem width_below_floor {n : ℕ} (hn : 1 ≤ n) (S : Set ℂ) :
    Encl (Real.exp 1) (partialSum 1 n) (width 1 n) ∧
    ¬ Sums S (width 1 n) ((Real.exp 1 - partialSum 1 n : ℝ) : ℂ) := by
  refine ⟨encl_e n, fun h => ?_⟩
  have hw : width 1 n < 1 := by
    rw [ComparatorModel.width_one, div_lt_one (by positivity)]
    have hf : (n + 1) * n ≤ (n + 1).factorial := by
      rw [Nat.factorial_succ]; exact Nat.mul_le_mul_left _ (Nat.self_le_factorial n)
    have : n + 2 < (n + 1).factorial * (n + 1) := by
      have := Nat.mul_le_mul_right (n + 1) hf
      nlinarith
    exact_mod_cast this
  have := sums_small (by exact_mod_cast hw) h
  exact (e_error_pos n).ne' (by exact_mod_cast this)

/-- Scaling down: an enclosure's width shrinks with the scale, gln's budget does not. -/
theorem scaling_contrast {x a w : ℝ} (h : Encl x a w) :
    Encl (1 / 2 * x) (1 / 2 * a) (1 / 2 * w) ∧ max 1 ‖(1 / 2 : ℂ)‖ = 1 := by
  refine ⟨h.smul (by norm_num), max_eq_left ?_⟩
  norm_num

/-- gln's Certified constrains only differences between two evaluations: any constant
function is certified with budget 0, whatever its value. -/
theorem certified_const {P : Type} [Grand.Limit.Divisors P] (G : Set P) (B K ϑ : P → ℝ) (δ : ℝ)
    (F : Set ((P → ℝ) × (P → ℝ))) (m : ℕ) (c : GaussianTensorProducts.Cls P) :
    Certified G B K ϑ 0 δ F m fun _ _ => c := by
  refine ⟨le_rfl, ?_⟩
  intro 𝒦 _ S Λ V V' W W' l hk hv hl hw
  have := (Certified.null (G := G) (B := B) (K := K) (ϑ := ϑ) (δ := δ) (F := F) (m := m) le_rfl).2
    hk hv hl hw
  simpa using this

/-! ## 4. The shape of EffectiveCertificate -/

/-- Shape of EffectiveCertificate, with one computable parameter function. -/
def EffShape (C : ℕ → ℕ → Prop) : Prop := ∃ mf : ℕ → ℕ, Computable mf ∧ ∀ l, C l (mf l)

/-- Shape of exists_certAt. -/
def ExistsShape (C : ℕ → ℕ → Prop) : Prop := ∀ l, ∃ m, C l m

theorem EffShape.exists {C : ℕ → ℕ → Prop} (h : EffShape C) : ExistsShape C :=
  let ⟨mf, _, hc⟩ := h; fun l => ⟨mf l, hc l⟩

/-- Existence alone does not give an effective certificate. -/
theorem exists_not_eff : ∃ C : ℕ → ℕ → Prop, ExistsShape C ∧ ¬ EffShape C := by
  have hcount : Countable {f : ℕ → ℕ // Computable f} := by
    have : {p : ℕ →. ℕ | Nat.Partrec p} ⊆ Set.range Nat.Partrec.Code.eval := fun p hp =>
      Nat.Partrec.Code.exists_code.1 hp
    have := (Set.countable_range _ |>.mono this).to_subtype
    refine Function.Injective.countable
      (f := fun f : {f : ℕ → ℕ // Computable f} =>
        (⟨(f.1 : ℕ →. ℕ), Partrec.nat_iff.1 f.2⟩ : {p : ℕ →. ℕ | Nat.Partrec p})) ?_
    intro f g e
    exact Subtype.ext (funext fun n => Part.some_injective (congrFun (congrArg Subtype.val e) n))
  have hne : ∃ g : ℕ → ℕ, ¬ Computable g := by
    by_contra hcon
    push Not at hcon
    have : Countable (ℕ → ℕ) := Countable.of_equiv _ (Equiv.subtypeUnivEquiv hcon)
    obtain ⟨F, hF⟩ := exists_surjective_nat (ℕ → ℕ)
    obtain ⟨k, hk⟩ := hF fun i => F i i + 1
    have := congrFun hk k
    simp at this
  obtain ⟨g, hg⟩ := hne
  refine ⟨fun l m => m = g l, fun l => ⟨g l, rfl⟩, ?_⟩
  rintro ⟨mf, hmf, hc⟩
  exact hg (funext hc ▸ hmf)

/-- Degree n certifies e to within 1/(l+1). -/
def CertE (l n : ℕ) : Prop := width 1 n ≤ 1 / (l + 1)

theorem tol_pos (l : ℕ) : (0 : ℚ) < 1 / (l + 1) := by positivity

theorem certE_iff (l n : ℕ) : CertE l n ↔ ComparatorModel.ratVerdict (width 1 n) (1 / (l + 1)) = true :=
  (stop_iff (tol_pos l) n).symm

/-- An explicit degree that always suffices. -/
def degreeFor (l : ℕ) : ℕ := 3 * (l + 1)

theorem degreeFor_spec (l : ℕ) : CertE l (degreeFor l) := by
  refine (width_one_le _).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [degreeFor]; push_cast; linarith

theorem computable_degreeFor : Computable degreeFor :=
  (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.succ)).to_comp

/-- The paper's enclosure meets the shape of gln's EffectiveCertificate. -/
theorem eff_certE : EffShape CertE := ⟨degreeFor, computable_degreeFor, degreeFor_spec⟩

/-- The stopping loop never goes past that explicit degree. -/
theorem stop_le_degreeFor (l : ℕ) : stopDegree (tol_pos l) ≤ degreeFor l :=
  Nat.find_min' _ ((certE_iff l _).1 (degreeFor_spec l))

/-- The emitted interval contains e. -/
theorem emit_contains (l : ℕ) :
    ((emit (tol_pos l)).1 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ (emit (tol_pos l)).2 :=
  ⟨(emit_certified _).1, (emit_certified _).2.1⟩

/-- A looser tolerance accepts every certificate of a tighter one, as in gln's at_mono. -/
theorem certE_mono {l l' n : ℕ} (h : l' ≤ l) (hc : CertE l n) : CertE l' n :=
  hc.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h))

end AssumedCert

#print axioms AssumedCert.encl_e
#print axioms AssumedCert.Encl.nonneg
#print axioms AssumedCert.Encl.exact
#print axioms AssumedCert.Encl.le
#print axioms AssumedCert.Encl.add
#print axioms AssumedCert.Encl.smul
#print axioms AssumedCert.Encl.sum
#print axioms AssumedCert.Encl.sq
#print axioms AssumedCert.certified_rules
#print axioms AssumedCert.sums_floor
#print axioms AssumedCert.sums_small
#print axioms AssumedCert.e_error_pos
#print axioms AssumedCert.width_below_floor
#print axioms AssumedCert.scaling_contrast
#print axioms AssumedCert.certified_const
#print axioms AssumedCert.EffShape.exists
#print axioms AssumedCert.exists_not_eff
#print axioms AssumedCert.tol_pos
#print axioms AssumedCert.certE_iff
#print axioms AssumedCert.degreeFor_spec
#print axioms AssumedCert.computable_degreeFor
#print axioms AssumedCert.eff_certE
#print axioms AssumedCert.stop_le_degreeFor
#print axioms AssumedCert.emit_contains
#print axioms AssumedCert.certE_mono
