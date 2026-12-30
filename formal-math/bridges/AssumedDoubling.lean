import AssumedProduct

/-!
# D and gln's doubling constructions

Paper: §01-§03, §A.1.
gln, imported: GeneralLinearForms.SatakeSystemBackground.ten
  (AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean).
gln, not imported:
* ArtinGalois.TDbl.LocalDoublingIntegral and LocalDoublingUnfolding
  (ArtinConjecture/GaloisFields/LFunctions/Doubling/Defs.lean, closure 376).
* St_dbl (AutomorphicForms/GeneralLinear/WhittakerExponentBound/DoublingInequality.lean) and
  its proof (AutomorphicForms/GeneralLinear/Proofs/WhittakerExponentBound/Doubling/DoublingInequality.lean,
  closure 65); ht is in AutomorphicForms/GeneralLinear/Background/SatakeExponents.lean.
The finite double sum, the height function and the halving argument below are simplified
models of those definitions, written for this comparison.
-/

namespace AssumedDoubling

open ShortestRouteBridge (Split)
open FanForestKnowsAt
open AssumedProduct
open GeneralLinearForms.SatakeSystemBackground (ten)

/-! ## 1. What D does to a count -/

theorem D_adds_one {f : Forest} {v : Addr} (hv : v ∈ f.live) :
    count (splitAt f .D v) = count f + 1 := count_splitAt .D hv

/-- §03: one D doubles the whole count only when the group has one terminal. -/
theorem D_doubles_iff {f : Forest} {v : Addr} (hv : v ∈ f.live) :
    count (splitAt f .D v) = 2 * count f ↔ count f = 1 := by
  rw [D_adds_one hv]; omega

theorem D_all_doubles {f : Forest} (h : WF f) : count (fillAll .D f f.live) = 2 * count f := by
  rw [count_fillAll h, mul_comm]; rfl

/-- k rounds of D at every socket. -/
def rounds : ℕ → Forest → Forest
  | 0, f => f
  | k + 1, f => rounds k (fillAll .D f f.live)

theorem wf_fillAll (s : Split) : ∀ (L : List Addr) (f : Forest), WF f → L.Nodup →
    (∀ v ∈ L, v ∈ f.live) → WF (fillAll s f L)
  | [], _, h, _, _ => h
  | v :: L, f, h, hn, hL => by
    rw [List.nodup_cons] at hn
    refine wf_fillAll s L _ (wf_splitAt h s (hL v (by simp))) hn.2 fun w hw => ?_
    have hne : w ≠ v := fun e => hn.1 (e ▸ hw)
    simp only [splitAt, List.mem_append]
    exact Or.inl ((List.mem_erase_of_ne hne).2 (hL w (by simp [hw])))

theorem count_rounds : ∀ (k : ℕ) (f : Forest), WF f → count (rounds k f) = 2 ^ k * count f
  | 0, f, _ => by simp [rounds]
  | k + 1, f, h => by
    rw [rounds, count_rounds k _ (wf_fillAll .D _ f h h.live_nodup fun _ => id), D_all_doubles h]
    ring

/-! ## 2. The doubling inequality: a tensor square -/

/-- The exponent that St_dbl doubles. -/
noncomputable def ht (q : ℝ) (z : ℂ) : ℝ := Real.log ‖z‖ / Real.log q

theorem ht_mul (q : ℝ) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : ht q (x * y) = ht q x + ht q y := by
  unfold ht
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), add_div]

theorem ht_sq (q : ℝ) {x : ℂ} (hx : x ≠ 0) : ht q (x * x) = 2 * ht q x := by
  rw [ht_mul q hx hx]; ring

theorem mem_ten_sq {a : Multiset ℂ} {x : ℂ} (hx : x ∈ a) : x * x ∈ ten a a :=
  Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- The core inequality of St_dbl: a bound on the squared exponent halves the excess. -/
theorem halving {h δ E : ℝ} (hsq : 2 * h ≤ 2 * δ + E) : 2 * (h - δ) ≤ E := by linarith

/-- The arithmetic core of the proof of St_dbl. -/
theorem doubling_core {q δ E : ℝ} {α : ℂ} (hα : α ≠ 0) (hbound : ht q (α * α) ≤ 2 * δ + E) :
    2 * (ht q α - δ) ≤ E := halving (by rwa [ht_sq q hα] at hbound)

/-- The tensor square squares the number of parameters. -/
theorem card_ten_sq (a : Multiset ℂ) : (ten a a).card = a.card ^ 2 := by rw [card_ten, sq]

/-- In the paper that is self-substitution (the catalog's sqr = M(x, x)), not D. -/
theorem self_subst_sq (p : Plan) : (p.subst p).size = p.size ^ 2 := by rw [Plan.size_subst, sq]

theorem self_subst_matches_ten (p : Plan) (a : Multiset ℂ) (h : a.card = p.size) :
    (ten a a).card = (p.subst p).size := by rw [card_ten_sq, self_subst_sq, h]

/-- Separation: D at every socket agrees with the tensor square only at size 2. -/
theorem D_all_eq_square_iff (p : Plan) :
    (p.subst Plan.bin).size = (p.subst p).size ↔ p.size = 2 := by
  rw [Plan.size_subst, Plan.size_subst]
  exact ⟨fun h => (Nat.eq_of_mul_eq_mul_left p.size_pos h).symm, fun h => by rw [h]; rfl⟩

/-- No number of rounds of D turns 3 into 9. -/
theorem no_rounds_three_nine (k : ℕ) : count (rounds k (seeds 3)) ≠ 9 := by
  rw [count_rounds k _ (wf_seeds 3)]
  change 2 ^ k * 3 ≠ 9
  intro h
  have h3 : 2 ^ k = 3 := by omega
  rcases k with _ | _ | k
  · simp at h3
  · simp at h3
  · have : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- D at every socket adds a constant to the logarithm of the count; self-substitution
doubles it, as the tensor square doubles ht. -/
theorem log_contrast (p : Plan) :
    Real.log (p.subst Plan.bin).size = Real.log p.size + Real.log 2 ∧
    Real.log (p.subst p).size = 2 * Real.log p.size := by
  have hp : (p.size : ℝ) ≠ 0 := by exact_mod_cast p.size_pos.ne'
  rw [self_subst_sq, Plan.size_subst]
  push_cast
  refine ⟨?_, by rw [Real.log_pow]; norm_num⟩
  rw [show Plan.bin.size = 2 from rfl]
  push_cast
  exact Real.log_mul hp (by norm_num)

/-! ## 3. The local doubling integral, on a finite group -/

section Finite
variable {G : Type} [Group G] [Fintype G]

/-- Shape of LocalDoublingIntegral: ∑ γ, (∑ l, χ γ * φ (l γ) * ψ l) * f γ. -/
def dbl (χ φ ψ f : G → ℂ) : ℂ := ∑ γ, (∑ l, χ γ * φ (l * γ) * ψ l) * f γ

/-- The change of variables u = l γ behind LocalDoublingUnfolding. -/
theorem dbl_unfold (χ : G →* ℂ) (φ ψ f : G → ℂ) :
    dbl χ φ ψ f = ∑ l, ∑ u, φ u * χ u * ψ l * (χ l)⁻¹ * f (l⁻¹ * u) := by
  unfold dbl
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft l) _ _ fun γ => ?_
  have hl : χ l ≠ 0 := (Group.isUnit l).map χ |>.ne_zero
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul]
  field_simp

/-- The reindexing (γ, l) ↦ (l γ, l) is a bijection of G × G. -/
def shear : G × G ≃ G × G where
  toFun p := (p.2 * p.1, p.2)
  invFun p := (p.2⁻¹ * p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- With a factorizing coefficient the double sum is a product of two single sums. -/
theorem dbl_factor (χ : G →* ℂ) (φ ψ A B : G → ℂ) (f : G → ℂ)
    (hf : ∀ l u, f (l⁻¹ * u) = A u * B l) :
    dbl χ φ ψ f = (∑ u, φ u * χ u * A u) * ∑ l, ψ l * (χ l)⁻¹ * B l := by
  rw [dbl_unfold, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hf]; ring

end Finite

/-- Separation: the unfolding moves points of a fixed finite set bijectively, while no
bijection carries the leaves before a D to the leaves after it. -/
theorem no_bijection_D {f : Forest} (h : WF f) {v : Addr} (hv : v ∈ f.live) :
    IsEmpty (f.live.toFinset ≃ (splitAt f .D v).live.toFinset) := by
  refine ⟨fun e => ?_⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_coe, List.toFinset_card_of_nodup h.live_nodup,
    List.toFinset_card_of_nodup (wf_splitAt h .D hv).live_nodup] at hc
  have := D_adds_one hv
  simp only [count] at this
  omega

abbrev C3 := Multiplicative (ZMod 3)

def spike (g : C3) : ℂ := if g = Multiplicative.ofAdd 1 then 1 else 0
def atOne (g : C3) : ℂ := if g = 1 then 1 else 0

/-- The two test functions of the double sum are not interchangeable, unlike the two
symmetric children of a D fan (§01). -/
theorem dbl_asymmetric : dbl (fun _ => 1) spike atOne spike ≠ dbl (fun _ => 1) atOne spike spike := by
  have hu : (Finset.univ : Finset C3) = {1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} := by decide
  have e1 : (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1 : C3) = Multiplicative.ofAdd 2 := by decide
  have e2 : (Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 1 : C3) = 1 := by decide
  have n1 : (1 : C3) ≠ Multiplicative.ofAdd 1 := by decide
  have n2 : (1 : C3) ≠ Multiplicative.ofAdd 2 := by decide
  have n3 : (Multiplicative.ofAdd 1 : C3) ≠ Multiplicative.ofAdd 2 := by decide
  simp [dbl, spike, atOne, hu, e1, n1, n2, n3, n1.symm, n2.symm]

end AssumedDoubling

#print axioms AssumedDoubling.D_adds_one
#print axioms AssumedDoubling.D_doubles_iff
#print axioms AssumedDoubling.D_all_doubles
#print axioms AssumedDoubling.wf_fillAll
#print axioms AssumedDoubling.count_rounds
#print axioms AssumedDoubling.ht_mul
#print axioms AssumedDoubling.ht_sq
#print axioms AssumedDoubling.mem_ten_sq
#print axioms AssumedDoubling.halving
#print axioms AssumedDoubling.doubling_core
#print axioms AssumedDoubling.card_ten_sq
#print axioms AssumedDoubling.self_subst_sq
#print axioms AssumedDoubling.self_subst_matches_ten
#print axioms AssumedDoubling.D_all_eq_square_iff
#print axioms AssumedDoubling.no_rounds_three_nine
#print axioms AssumedDoubling.log_contrast
#print axioms AssumedDoubling.dbl_unfold
#print axioms AssumedDoubling.dbl_factor
#print axioms AssumedDoubling.no_bijection_D
#print axioms AssumedDoubling.dbl_asymmetric
