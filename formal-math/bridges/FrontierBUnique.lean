import AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.TopModulusRoots
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import FrontierMultOne
import ComparatorModel

/-!
# Frontier row 2b: finite and tolerant determination

Paper side: §A.6 (expression trees over x, y, z with + and ×; one fixture value does not
determine the polynomial), §01 and §A.1 (receipts), §10 (complementary rails), §02 (signed
lanes), §09 (the exponential recurrence).

gln side (imported, unmodified):
* 'e1_one' in AnabelianGeometry/Foundations/LinearAlgebra/PowerSums/CoefficientVanishing.lean:
  a combination of s.card exponentials that vanishes at n = 0, …, s.card has zero coefficients.
* 'ps', 'mm', 'ps_inj' in .../EtaleCohomology/WeightGap/TopModulusRoots.lean: power sums of a
  multiset of nonzero roots on any tail determine the multiset.

Mathlib (not gln): 'ModularForm.sturm_bound_levelOne'.

Created here: the probe family (2^n, 3^n, 5^n). The paper evaluates at one fixture and
compares polynomials by exact coefficient maps.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace FrontierBUnique

open Finset Filter
open FrontierMultOne (Rigid AgreeOn AgreeAE not_rigid Reachable fanData fanData_beyond)
open FanForestKnowsAt
open ShortestRouteBridge (Split)
open PadicSections.G.FunctionFieldLanglands (e1_one)
open PadicSections.G.FunctionFieldLanglands.GenericPurity (ps mm ps_add ps_inj powerSum_pairwiseMul
  mem_pairwiseMul)

/-! ## 1. Shared shapes -/

section Shapes
variable {X O : Type*}

/-- A finite bound: agreement at the places 0, …, b − 1. -/
def AgreeBelow (loc : X → ℕ → O) (b : ℕ) (x y : X) : Prop := ∀ i < b, loc x i = loc y i

/-- Agreement on the window n₀, …, n₀ + w. -/
def AgreeWindow (loc : X → ℕ → O) (n₀ w : ℕ) (x y : X) : Prop := ∀ i ≤ w, loc x (n₀ + i) = loc y (n₀ + i)

/-- If some window of fixed length suffices wherever it starts, the cofinite form holds. -/
theorem rigid_ae_of_windows {C : X → Prop} {loc : X → ℕ → O} {same : X → X → Prop} (w : ℕ)
    (h : ∀ n₀, Rigid C (AgreeWindow loc n₀ w) same) : Rigid C (AgreeAE loc) same := by
  intro x y hx hy ha
  have ha' : ∀ᶠ v in cofinite, loc x v = loc y v := ha
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at ha'
  obtain ⟨n₀, hn⟩ := ha'
  exact h n₀ x y hx hy fun i _ => hn _ (Nat.le_add_right _ _)

open scoped MatrixGroups in
/-- Mathlib's level-one Sturm bound in the shared shape: the q-expansion coefficients up to
k/12 determine a modular form of weight k. -/
theorem sturm_rigid (k : ℤ) :
    Rigid (fun _ : ModularForm 𝒮ℒ k => True)
      (AgreeBelow (fun f i => (UpperHalfPlane.qExpansion 1 f).coeff i) (k.toNat / 12 + 1)) Eq := by
  intro f g _ _ h
  rw [← sub_eq_zero]
  apply ModularForm.sturm_bound_levelOne
  have e : UpperHalfPlane.qExpansion 1 (f - g : ModularForm 𝒮ℒ k) =
      UpperHalfPlane.qExpansion 1 f - UpperHalfPlane.qExpansion 1 g := by
    rw [FunLike.coe_sub]; exact ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g
  rw [e]
  refine lt_of_lt_of_le (b := ((k.toNat / 12 + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self _) ?_
  refine PowerSeries.nat_le_order _ _ fun i hi => ?_
  rw [map_sub]; exact sub_eq_zero.2 (h i hi)

end Shapes

/-! ## 2. gln's power sums on a finite window -/

theorem ps_eq_sum {K : Type} [Field K] [DecidableEq K] (M : Multiset K) (s : Finset K)
    (hM : M.toFinset ⊆ s) (n : ℕ) : ps M n = ∑ x ∈ s, (M.count x : K) * x ^ n := by
  rw [ps, Finset.sum_multiset_map_count, Finset.sum_subset hM]
  · simp
  · intro x _ hx
    rw [Multiset.count_eq_zero.2 (by simpa using hx), zero_smul]

/-- The finite form of gln's 'ps_inj', derived from gln's 'e1_one': any window of
s.card + 1 consecutive power sums determines the multiset. -/
theorem eq_of_ps_window {K : Type} [Field K] [CharZero K] [DecidableEq K] {A B : Multiset K}
    (hA : 0 ∉ A) (hB : 0 ∉ B) (n₀ : ℕ)
    (h : ∀ n, n ≤ (A + B).toFinset.card → ps A (n₀ + n) = ps B (n₀ + n)) : A = B := by
  set s := (A + B).toFinset with hs
  have s0 : ∀ x ∈ s, x ≠ 0 := by
    rintro x hx rfl
    simp [hs, hA, hB] at hx
  ext x
  by_cases hx : x ∈ s
  · have := e1_one s (fun y => ((A.count y : K) - B.count y) * y ^ n₀) id (fun n hn => by
      have := h n hn
      rw [ps_eq_sum A s (by simp [hs]), ps_eq_sum B s (by simp [hs]), ← sub_eq_zero,
        ← Finset.sum_sub_distrib] at this
      rw [← this]
      exact Finset.sum_congr rfl fun y _ => by simp only [id]; ring) x hx fun k _ e => e
    have := (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (s0 x hx))
    exact_mod_cast sub_eq_zero.1 this
  · simp only [hs, Multiset.mem_toFinset, Multiset.mem_add, not_or] at hx
    simp [hx]

/-! ## 3. The expression trees of §A.6 -/

/-- Binary expression trees over x, y, z with internal + or ×. -/
inductive Expr where
  | x | y | z
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving DecidableEq, Repr

namespace Expr

def leaves : Expr → ℕ
  | x | y | z => 1
  | add a b | mul a b => a.leaves + b.leaves

def eval (p q r : ℚ) : Expr → ℚ
  | x => p
  | y => q
  | z => r
  | add a b => a.eval p q r + b.eval p q r
  | mul a b => a.eval p q r * b.eval p q r

/-- A monomial x^a y^b z^c. -/
abbrev Mono := ℕ × ℕ × ℕ

def monoMul (m m' : Mono) : Mono := (m.1 + m'.1, m.2.1 + m'.2.1, m.2.2 + m'.2.2)

/-- The polynomial of an expression, as the multiset of its monomials. The multiplicity of
a monomial is its coefficient. -/
def poly : Expr → Multiset Mono
  | x => {(1, 0, 0)}
  | y => {(0, 1, 0)}
  | z => {(0, 0, 1)}
  | add a b => a.poly + b.poly
  | mul a b => a.poly.bind fun m => b.poly.map (monoMul m)

def monoEval (p q r : ℚ) (m : Mono) : ℚ := p ^ m.1 * q ^ m.2.1 * r ^ m.2.2

theorem sum_bind_map (A B : Multiset Mono) (g : Mono → ℚ) (hg : ∀ m m', g (monoMul m m') = g m * g m') :
    ((A.bind fun m => B.map (monoMul m)).map g).sum = (A.map g).sum * (B.map g).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons m A ih =>
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_map,
      Multiset.map_cons, Multiset.sum_cons, add_mul]
    simp [hg, Multiset.sum_map_mul_left]

/-- Evaluating an expression is summing over its monomials. -/
theorem eval_eq_poly (p q r : ℚ) (e : Expr) : e.eval p q r = (e.poly.map (monoEval p q r)).sum := by
  induction e with
  | x | y | z => simp [eval, poly, monoEval]
  | add a b iha ihb => simp [eval, poly, iha, ihb]
  | mul a b iha ihb =>
    rw [eval, poly, iha, ihb, sum_bind_map]
    intro m m'; simp only [monoEval, monoMul, pow_add]; ring

theorem leaves_pos (e : Expr) : 1 ≤ e.leaves := by
  induction e <;> simp only [leaves] <;> omega

theorem card_poly_le (e : Expr) : Multiset.card e.poly ≤ 2 ^ (e.leaves - 1) := by
  induction e with
  | x | y | z => simp [poly, leaves]
  | add a b iha ihb =>
    simp only [poly, leaves, Multiset.card_add]
    have ha := a.leaves_pos; have hb := b.leaves_pos
    have h1 : 2 ^ (a.leaves - 1) ≤ 2 ^ (a.leaves + b.leaves - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (b.leaves - 1) ≤ 2 ^ (a.leaves + b.leaves - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [show a.leaves + b.leaves - 1 = (a.leaves + b.leaves - 2) + 1 by omega, pow_succ]; omega
  | mul a b iha ihb =>
    have hc : ∀ A : Multiset Mono, Multiset.card (A.bind fun m => b.poly.map (monoMul m)) =
        Multiset.card A * Multiset.card b.poly := by
      intro A
      induction A using Multiset.induction_on with
      | empty => simp
      | cons m A ih =>
        rw [Multiset.cons_bind, Multiset.card_add, ih, Multiset.card_map, Multiset.card_cons]; ring
    have ha := a.leaves_pos; have hb := b.leaves_pos
    rw [poly, leaves, hc]
    calc _ ≤ 2 ^ (a.leaves - 1) * 2 ^ (b.leaves - 1) := Nat.mul_le_mul iha ihb
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ## 4. Geometric probes are gln's power sums -/

/-- Code of a monomial: its value at (2, 3, 5). -/
def code (m : Mono) : ℕ := 2 ^ m.1 * 3 ^ m.2.1 * 5 ^ m.2.2

def root (m : Mono) : ℚ := code m

theorem code_pos (m : Mono) : 0 < code m := by unfold code; positivity

theorem code_mul (m m' : Mono) : code (monoMul m m') = code m * code m' := by
  simp only [code, monoMul, pow_add]; ring

theorem factorization_code (m : Mono) :
    (code m).factorization = Finsupp.single 2 m.1 + Finsupp.single 3 m.2.1 + Finsupp.single 5 m.2.2 := by
  unfold code
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization, Nat.prime_five.factorization]
  simp

theorem code_injective : Function.Injective code := by
  intro m m' h
  have e := congrArg Nat.factorization h
  rw [factorization_code, factorization_code] at e
  have h2 := DFunLike.congr_fun e 2
  have h3 := DFunLike.congr_fun e 3
  have h5 := DFunLike.congr_fun e 5
  simp at h2 h3 h5
  exact Prod.ext h2 (Prod.ext h3 h5)

theorem root_injective : Function.Injective root := fun _ _ h => code_injective (Nat.cast_injective h)

theorem root_ne_zero (m : Mono) : root m ≠ 0 := Nat.cast_ne_zero.2 (code_pos m).ne'

/-- The multiset of roots attached to an expression. -/
def roots (e : Expr) : Multiset ℚ := e.poly.map root

theorem zero_notMem_roots (e : Expr) : (0 : ℚ) ∉ e.roots := by
  simp only [roots, Multiset.mem_map, not_exists, not_and]
  exact fun m _ => root_ne_zero m

/-- + on expressions is multiset addition on roots. -/
theorem roots_add (a b : Expr) : (add a b).roots = a.roots + b.roots := by simp [roots, poly]

/-- × on expressions is gln's pairwise product 'mm' on roots. -/
theorem roots_mul (a b : Expr) : (mul a b).roots = mm a.roots b.roots := by
  simp only [roots, poly, mm, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun m _ => Multiset.map_congr rfl fun m' _ => ?_
  simp [root, code_mul]

/-- The n-th probe: the value at (2^n, 3^n, 5^n). -/
def probe (e : Expr) (n : ℕ) : ℚ := e.eval (2 ^ n) (3 ^ n) (5 ^ n)

theorem probe_eq_ps (e : Expr) (n : ℕ) : e.probe n = ps e.roots n := by
  induction e with
  | x | y | z => simp [probe, eval, roots, poly, root, code]
  | add a b iha ihb => rw [roots_add, ps_add, ← iha, ← ihb]; rfl
  | mul a b iha ihb => rw [roots_mul, powerSum_pairwiseMul, ← iha, ← ihb]; rfl

theorem roots_inj {e f : Expr} (h : e.roots = f.roots) : e.poly = f.poly :=
  Multiset.map_injective root_injective h

/-- The cofinite form holds here, through gln's 'ps_inj': agreement at all but finitely
many probes determines the polynomial. -/
theorem poly_rigid_ae : Rigid (fun _ : Expr => True) (AgreeAE probe) (AgreeOn poly) := by
  intro e f _ _ h
  have h' : ∀ᶠ v in cofinite, e.probe v = f.probe v := h
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at h'
  obtain ⟨n₀, hn⟩ := h'
  exact roots_inj (ps_inj (zero_notMem_roots e) (zero_notMem_roots f) n₀ fun n hn' => by
    rw [← probe_eq_ps, ← probe_eq_ps]; exact hn n hn')

/-- Finite window: agreement on any window of length one more than the number of distinct
monomials involved determines the polynomial. -/
theorem poly_eq_of_window {e f : Expr} (n₀ : ℕ)
    (h : AgreeWindow probe n₀ (e.roots + f.roots).toFinset.card e f) : e.poly = f.poly :=
  roots_inj (eq_of_ps_window (zero_notMem_roots e) (zero_notMem_roots f) n₀ fun n hn => by
    rw [← probe_eq_ps, ← probe_eq_ps]; exact h n hn)

/-- A bound that depends only on the number of leaves, as Sturm's depends only on the
weight: for expressions with at most m leaves, any 2^m + 1 consecutive probes suffice. -/
theorem poly_rigid_window (m n₀ : ℕ) :
    Rigid (fun e : Expr => e.leaves ≤ m) (AgreeWindow probe n₀ (2 ^ m)) (AgreeOn poly) := by
  intro e f he hf h
  refine poly_eq_of_window n₀ fun n hn => h n (hn.trans ?_)
  have b : ∀ g : Expr, g.leaves ≤ m → Multiset.card g.roots ≤ 2 ^ (m - 1) := fun g hg => by
    rw [roots, Multiset.card_map]
    exact g.card_poly_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hm : 1 ≤ m := e.leaves_pos.trans he
  calc _ ≤ Multiset.card (e.roots + f.roots) := Multiset.toFinset_card_le _
    _ ≤ 2 ^ (m - 1) + 2 ^ (m - 1) := by rw [Multiset.card_add]; exact add_le_add (b e he) (b f hf)
    _ = 2 ^ m := by rw [← two_mul, ← pow_succ']; congr 1; omega

/-- The prefix form of the same bound. -/
theorem poly_rigid_below (m : ℕ) :
    Rigid (fun e : Expr => e.leaves ≤ m) (AgreeBelow probe (2 ^ m + 1)) (AgreeOn poly) :=
  (poly_rigid_window m 0).mono (fun _ h => h) (fun _ _ h i hi => by simpa using h i (by omega))
    fun _ _ h => h

/-! ### The §A.6 fixture -/

def f₀ : Expr := mul (add x y) z
def f₁ : Expr := add (mul x z) (mul y z)
def f₂ : Expr := add (add x x) (mul y z)
def fixture (e : Expr) : ℚ := e.eval (1 / 3) (1 / 2) 2

/-- (x+y)z and xz+yz are the same polynomial. -/
theorem fixture_same : f₀.poly = f₁.poly ∧ f₀ ≠ f₁ := by decide

/-- 2x+yz differs from f by x(z−2). -/
theorem fixture_diff (p q r : ℚ) : f₀.eval p q r - f₂.eval p q r = p * (r - 2) := by
  simp only [f₀, f₂, eval]; ring

/-- Separation: the single fixture value does not determine the polynomial. -/
theorem fixture_not_rigid : ¬ Rigid (fun e : Expr => e.leaves ≤ 4) (AgreeOn fixture) (AgreeOn poly) :=
  not_rigid (x := f₀) (y := f₂) (by decide) (by decide)
    (by norm_num [AgreeOn, fixture, f₀, f₂, eval]) (by unfold AgreeOn; decide)

/-- Separation: probes determine the polynomial, not the tree. -/
theorem tree_not_rigid : ¬ Rigid (fun _ : Expr => True) (AgreeOn probe) Eq :=
  not_rigid (x := f₀) (y := f₁) trivial trivial
    (funext fun n => by rw [probe_eq_ps, probe_eq_ps, roots, roots, fixture_same.1]) fixture_same.2

/-- Separation: without a size bound, no fixed prefix of gln-style exponential sums
suffices. This is stated for general combinations, since + and × alone give only positive
coefficients. -/
theorem no_uniform_bound (b : ℕ) :
    ∃ c : Fin (b + 1) → ℚ, c ≠ 0 ∧ ∀ n < b, ∑ i : Fin (b + 1), c i * ((i : ℕ) + 1 : ℚ) ^ n = 0 := by
  let L : (Fin (b + 1) → ℚ) →ₗ[ℚ] (Fin b → ℚ) :=
    { toFun := fun c n => ∑ i : Fin (b + 1), c i * ((i : ℕ) + 1 : ℚ) ^ (n : ℕ)
      map_add' := fun c d => by funext n; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by funext n; simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨c, hc, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp))
  exact ⟨c, hne, fun n hn => congrFun (LinearMap.mem_ker.1 hc) ⟨n, hn⟩⟩

end Expr

/-! ## 5. Redundancy inside the paper's forests -/

/-- c occurs in some recorded cohort. -/
def IsChild (f : Forest) (c : Addr) : Prop := ∃ r ∈ f.fans, c ∈ r.2

/-- The occurrences present are exactly the k seeds and the recorded children, and every
child lies beyond the seeds. -/
def Rooted (k : ℕ) (f : Forest) : Prop :=
  (∀ c, (c ∈ f.live ∨ ∃ r ∈ f.fans, r.1 = c) ↔ (c < k ∨ IsChild f c)) ∧
    k ≤ f.next ∧ ∀ c, IsChild f c → k ≤ c

theorem rooted_seeds (k : ℕ) : Rooted k (seeds k) :=
  ⟨fun c => by simp [seeds, IsChild], le_rfl, fun c hc => by simp [seeds, IsChild] at hc⟩

theorem rooted_splitAt {k : ℕ} {f : Forest} (hw : WF f) (h : Rooted k f) (s : Split) {v : Addr}
    (hv : v ∈ f.live) : Rooted k (splitAt f s v) := by
  obtain ⟨h, hk, hge⟩ := h
  have hch : ∀ c, IsChild (splitAt f s v) c ↔ c ∈ fresh f.next (arity s) ∨ IsChild f c := fun c => by
    simp [IsChild, splitAt]
  have hsr : ∀ c, (∃ r ∈ (splitAt f s v).fans, r.1 = c) ↔ v = c ∨ ∃ r ∈ f.fans, r.1 = c := fun c => by
    simp [splitAt]
  have hlv : ∀ c, c ∈ (splitAt f s v).live ↔ (c ≠ v ∧ c ∈ f.live) ∨ c ∈ fresh f.next (arity s) :=
    fun c => by
      change c ∈ f.live.erase v ++ _ ↔ _
      rw [List.mem_append, hw.live_nodup.mem_erase_iff]
  refine ⟨fun c => ?_, le_trans hk (Nat.le_add_right _ _), fun c hc => ?_⟩
  · have hc := h c
    rw [hlv, hch, hsr]
    by_cases e : c = v
    · subst e
      have := hc.1 (Or.inl hv)
      exact ⟨fun _ => this.imp_right Or.inr, fun _ => Or.inr (Or.inl rfl)⟩
    · constructor
      · rintro ((⟨-, hl⟩ | hf) | (q | hr))
        · exact (hc.1 (Or.inl hl)).imp_right Or.inr
        · exact Or.inr (Or.inl hf)
        · exact absurd q.symm e
        · exact (hc.1 (Or.inr hr)).imp_right Or.inr
      · have back : (c < k ∨ IsChild f c) →
            ((c ≠ v ∧ c ∈ f.live) ∨ c ∈ fresh f.next (arity s)) ∨ v = c ∨ ∃ r ∈ f.fans, r.1 = c :=
          fun q => (hc.2 q).imp (fun hl => Or.inl ⟨e, hl⟩) Or.inr
        rintro (q | hf | q)
        · exact back (Or.inl q)
        · exact Or.inl (Or.inr hf)
        · exact back (Or.inr q)
  · rcases (hch c).1 hc with hf | hc
    · exact le_trans hk (mem_fresh.1 hf).1
    · exact hge c hc

theorem rooted_closeAt {k : ℕ} {f : Forest} (hw : WF f) (h : Rooted k f) {v : Addr} {D : List Addr}
    (hD : receipt f v = some D) (ht : ∀ c ∈ D, c ∈ f.live) : Rooted k (closeAt f v D) := by
  obtain ⟨h, hk, hge⟩ := h
  have hm := lookup_eq_some_mem hD
  have hsrc : ∀ r ∈ f.fans, r.1 ∉ D := fun r hr hc => hw.src_closed r hr (ht _ hc)
  have hvD : v ∉ D := hsrc _ hm
  have hch : ∀ c, IsChild (closeAt f v D) c ↔ IsChild f c ∧ c ∉ D := by
    intro c
    constructor
    · rintro ⟨r, hr, hc⟩
      obtain ⟨hr, hne⟩ := mem_closeAt_fans.1 hr
      exact ⟨⟨r, hr, hc⟩, fun hcD => hne (hw.one_parent r hr _ hm c hc hcD)⟩
    · rintro ⟨⟨⟨u, E⟩, hr, hc⟩, hn⟩
      refine ⟨(u, E), mem_closeAt_fans.2 ⟨hr, fun e => hn ?_⟩, hc⟩
      dsimp only at e hc
      subst e
      have := (receipt_iff_mem hw.one_receipt).2 hr
      rw [hD] at this; cases this; exact hc
  have hsr : ∀ c, (∃ r ∈ (closeAt f v D).fans, r.1 = c) ↔ (∃ r ∈ f.fans, r.1 = c) ∧ c ≠ v := by
    intro c
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, (mem_closeAt_fans.1 hr).1, rfl⟩, (mem_closeAt_fans.1 hr).2⟩
    · rintro ⟨⟨r, hr, rfl⟩, hne⟩
      exact ⟨r, mem_closeAt_fans.2 ⟨hr, hne⟩, rfl⟩
  refine ⟨fun c => ?_, hk, fun c hc => hge c ((hch c).1 hc).1⟩
  have hc := h c
  rw [mem_closeAt_live, hch, hsr]
  by_cases e : c = v
  · subst e
    exact ⟨fun _ => (hc.1 (Or.inr ⟨_, hm, rfl⟩)).imp_right fun q => ⟨q, hvD⟩,
      fun _ => Or.inl (Or.inl rfl)⟩
  by_cases hd : c ∈ D
  · constructor
    · rintro ((q | ⟨-, q⟩) | ⟨⟨r, hr, rfl⟩, -⟩)
      · exact absurd q e
      · exact absurd hd q
      · exact absurd hd (hsrc r hr)
    · rintro (q | ⟨-, q⟩)
      · exact absurd q (not_lt.2 (hge c ⟨_, hm, hd⟩))
      · exact absurd hd q
  · constructor
    · rintro ((q | ⟨hl, -⟩) | ⟨hr, -⟩)
      · exact absurd q e
      · exact (hc.1 (Or.inl hl)).imp_right fun q => ⟨q, hd⟩
      · exact (hc.1 (Or.inr hr)).imp_right fun q => ⟨q, hd⟩
    · intro q
      exact (hc.2 (q.imp_right And.left)).imp (fun hl => Or.inr ⟨hl, hd⟩) fun hr => ⟨hr, e⟩

theorem rooted_step {k : ℕ} {f g : Forest} {m : Move} (hw : WF f) (h : Rooted k f)
    (hs : step f m = some g) : Rooted k g := by
  rcases step_cases hs with ⟨s, v, -, hv, rfl⟩ | ⟨b, -, h1, h2, h3⟩ | ⟨v, C, D, -, he, hD, rfl⟩
  · exact rooted_splitAt hw h s hv
  · simpa only [Rooted, IsChild, h1, h2, h3] using h
  · obtain ⟨D', hD', -, ht, -⟩ := enabled_iff.1 he
    rw [hD] at hD'
    cases hD'
    exact rooted_closeAt hw h hD ht

theorem rooted_exec {k : ℕ} {f : Forest} (hw : WF f) (h : Rooted k f) (ms : List Move) :
    Rooted k (exec f ms) := by
  induction ms generalizing f with
  | nil => exact h
  | cons m ms ih =>
    rw [exec]
    cases hs : step f m with
    | none => exact ih hw h
    | some g => exact ih (wf_step hw hs) (rooted_step hw h hs)

/-- The leaves can be read off the receipts alone: a leaf is a seed or a recorded child
that has no receipt of its own. -/
theorem live_iff_of_receipts {k : ℕ} {f : Forest} (hf : Reachable k f) (c : Addr) :
    c ∈ f.live ↔ (c < k ∨ IsChild f c) ∧ receipt f c = none := by
  obtain ⟨ms, rfl⟩ := hf
  have hw := wf_exec (wf_seeds k) ms
  rw [← (rooted_exec (wf_seeds k) (rooted_seeds k) ms).1 c, receipt, lookup_eq_none_iff]
  constructor
  · exact fun hl => ⟨Or.inl hl, fun r hr e => hw.src_closed r hr (e ▸ hl)⟩
  · rintro ⟨hl | ⟨r, hr, e⟩, hn⟩
    · exact hl
    · exact absurd e (hn r hr)

theorem isChild_congr {f g : Forest} (hw : WF f) (hw' : WF g) (h : ∀ c, receipt f c = receipt g c)
    (c : Addr) : IsChild f c ↔ IsChild g c := by
  constructor
  · rintro ⟨⟨u, E⟩, hr, hc⟩
    have := (receipt_iff_mem hw.one_receipt).2 hr
    rw [h] at this
    exact ⟨_, lookup_eq_some_mem this, hc⟩
  · rintro ⟨⟨u, E⟩, hr, hc⟩
    have := (receipt_iff_mem hw'.one_receipt).2 hr
    rw [← h] at this
    exact ⟨_, lookup_eq_some_mem this, hc⟩

/-- Redundancy in s = (L, F, B): given the seeds, F determines L. -/
theorem receipts_rigid_live (k : ℕ) :
    Rigid (Reachable k) (AgreeOn receipt) fun f g => ∀ c, c ∈ f.live ↔ c ∈ g.live := by
  intro f g hf hg h c
  rw [live_iff_of_receipts hf, live_iff_of_receipts hg, show receipt f = receipt g from h]
  obtain ⟨ms, rfl⟩ := hf
  obtain ⟨ms', rfl⟩ := hg
  rw [isChild_congr (wf_exec (wf_seeds k) ms) (wf_exec (wf_seeds k) ms') (congrFun h)]

/-- A finite bound on forests: for forests whose allocator is at most N, the receipts at
addresses below N determine both leaves and receipts. -/
theorem receipts_rigid_below (k N : ℕ) :
    Rigid (fun f => Reachable k f ∧ f.next ≤ N) (AgreeBelow receipt N) (AgreeOn fanData) := by
  rintro _ _ ⟨⟨ms, rfl⟩, hN⟩ ⟨⟨ms', rfl⟩, hN'⟩ h
  have hw := wf_exec (wf_seeds k) ms
  have hw' := wf_exec (wf_seeds k) ms'
  have hall : receipt (exec (seeds k) ms) = receipt (exec (seeds k) ms') := funext fun c => by
    by_cases hc : c < N
    · exact h c hc
    · have a := congrArg Prod.snd (fanData_beyond hw (le_trans hN (not_lt.1 hc)))
      have b := congrArg Prod.snd (fanData_beyond hw' (le_trans hN' (not_lt.1 hc)))
      exact a.trans b.symm
  have hl := receipts_rigid_live k _ _ ⟨ms, rfl⟩ ⟨ms', rfl⟩ hall
  funext c
  simp only [fanData, mem, hall, hl c]

/-- Separation: the converse fails. The same five leaves arise from different receipts. -/
theorem live_not_rigid_receipts :
    ¬ Rigid (Reachable 1) (fun f g => ∀ c, c ∈ f.live ↔ c ∈ g.live) (AgreeOn fun f => receipt f 1) :=
  not_rigid (x := exec (seeds 1) [D_ 0, T_ 1, D_ 2]) (y := exec (seeds 1) [D_ 0, D_ 1, T_ 2])
    ⟨_, rfl⟩ ⟨_, rfl⟩ (sameSet_iff.1 (by decide)) (by unfold AgreeOn; decide)

/-- Separation: receipts do not determine bonds. -/
theorem receipts_not_rigid_bonds  :
    ¬ Rigid (Reachable 3) (AgreeOn receipt) (AgreeOn Forest.bonds) := not_rigid (x := exec (seeds 3) [D_ 0]) (y := exec (seeds 3) [D_ 0, B_ 1 [3]])
    ⟨_, rfl⟩ ⟨_, rfl⟩ rfl (by unfold AgreeOn; decide)

/-! ## 6. Tolerance: complementary rails, signed lanes, the recurrence -/

/-- A finished comparison: inputs and the state after a maximal return run. -/
structure Finished where
  P : ℕ
  Q : ℕ
  g : Forest
  done : ComparatorModel.Maximal P Q g

/-- The two exits of §10. -/
def rails (r : Finished) : Bool → Bool
  | true => ComparatorModel.exitA r.P r.Q r.g
  | false => ComparatorModel.exitB r.P r.Q r.g

theorem rails_compl (r : Finished) : rails r false = !rails r true := by
  obtain ⟨a, b⟩ := ComparatorModel.maximal_correct r.done
  simp only [rails]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, a, b]; omega

/-- Unlike the Return guard ('guard_not_rigid_drop_one'), the verdict survives hiding
either exit. -/
theorem rails_rigid_drop_one (hidden : Bool) :
    Rigid (fun _ : Finished => True) (fun r r' => ∀ i, i ≠ hidden → rails r i = rails r' i)
      fun r r' => (r.P ≤ r.Q ↔ r'.P ≤ r'.Q) := by
  intro r r' _ _ h
  have e : rails r true = rails r' true := by
    cases hidden
    · exact h true (by decide)
    · have := h false (by decide)
      rw [rails_compl, rails_compl] at this
      simpa using this
  rw [← (ComparatorModel.maximal_correct r.done).1, ← (ComparatorModel.maximal_correct r'.done).1]
  exact iff_of_eq (congrArg (· = true) e)

/-- Separation: the exits do not determine the inputs. -/
theorem rails_not_rigid_inputs : ¬ Rigid (fun _ : Finished => True) (AgreeOn rails) (AgreeOn Finished.P) :=
  not_rigid (x := ⟨0, 0, _, ComparatorModel.runCmp_maximal 0 0⟩)
    (y := ⟨1, 1, _, ComparatorModel.runCmp_maximal 1 1⟩) trivial trivial
    (funext fun i => by
      cases i
      · simp [rails, ComparatorModel.runCmp_exitB]
      · have a := (ComparatorModel.verdict_iff 0 0).2 le_rfl
        have b := (ComparatorModel.verdict_iff 1 1).2 le_rfl
        exact a.trans b.symm)
    (by simp [AgreeOn])

/-- §02's canonical signed encoding: one port stays at one leaf. -/
def CanonLanes (l : ℕ × ℕ) : Prop := 1 ≤ l.1 ∧ 1 ≤ l.2 ∧ (l.1 = 1 ∨ l.2 = 1)

def laneDiff (l : ℕ × ℕ) : ℤ := (l.1 : ℤ) - l.2

theorem canonLanes_rigid : Rigid CanonLanes (AgreeOn laneDiff) Eq := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h h' e
  simp only [CanonLanes, AgreeOn, laneDiff, Prod.mk.injEq] at *
  omega

/-- For arbitrary lanes, the total and the difference together determine both lanes. -/
theorem lanes_rigid_sum_diff :
    Rigid (fun _ : ℕ × ℕ => True) (AgreeOn fun l => (l.1 + l.2, laneDiff l)) Eq := by
  rintro ⟨a, b⟩ ⟨c, d⟩ - - e
  simp only [AgreeOn, laneDiff, Prod.mk.injEq] at *
  omega

theorem lanes_not_rigid_diff : ¬ Rigid (fun _ : ℕ × ℕ => True) (AgreeOn laneDiff) Eq :=
  not_rigid (x := (1, 1)) (y := (2, 2)) trivial trivial rfl (by decide)

open ComparatorModel (term term_eq)

/-- §09: one term t_j with j ≥ 1 determines the nonnegative parameter u. -/
theorem term_rigid {j : ℕ} (hj : 1 ≤ j) :
    Rigid (fun u : ℚ => 0 ≤ u) (AgreeOn fun u => term u j) Eq := by
  intro u v hu hv e
  simp only [AgreeOn, term_eq] at e
  have hf : (j.factorial : ℚ) ≠ 0 := by positivity
  exact (pow_left_inj₀ hu hv (by omega)).1 ((div_left_inj' hf).1 e)

/-- The cofinite form holds for the recurrence of §09. -/
theorem term_rigid_ae : Rigid (fun u : ℚ => 0 ≤ u) (AgreeAE term) Eq :=
  rigid_ae_of_windows 1 fun n₀ u v hu hv h => term_rigid (j := n₀ + 1) (by omega) u v hu hv (h 1 le_rfl)

/-- Separation: t₀ = 1 says nothing about u. -/
theorem term_zero_not_rigid : ¬ Rigid (fun u : ℚ => 0 ≤ u) (AgreeOn fun u => term u 0) Eq :=
  not_rigid (x := 0) (y := 1) le_rfl zero_le_one rfl zero_ne_one

end FrontierBUnique

#print axioms FrontierBUnique.rigid_ae_of_windows
#print axioms FrontierBUnique.sturm_rigid
#print axioms FrontierBUnique.ps_eq_sum
#print axioms FrontierBUnique.eq_of_ps_window
#print axioms FrontierBUnique.Expr.sum_bind_map
#print axioms FrontierBUnique.Expr.eval_eq_poly
#print axioms FrontierBUnique.Expr.leaves_pos
#print axioms FrontierBUnique.Expr.card_poly_le
#print axioms FrontierBUnique.Expr.code_pos
#print axioms FrontierBUnique.Expr.code_mul
#print axioms FrontierBUnique.Expr.factorization_code
#print axioms FrontierBUnique.Expr.code_injective
#print axioms FrontierBUnique.Expr.root_injective
#print axioms FrontierBUnique.Expr.root_ne_zero
#print axioms FrontierBUnique.Expr.zero_notMem_roots
#print axioms FrontierBUnique.Expr.roots_add
#print axioms FrontierBUnique.Expr.roots_mul
#print axioms FrontierBUnique.Expr.probe_eq_ps
#print axioms FrontierBUnique.Expr.roots_inj
#print axioms FrontierBUnique.Expr.poly_rigid_ae
#print axioms FrontierBUnique.Expr.poly_eq_of_window
#print axioms FrontierBUnique.Expr.poly_rigid_window
#print axioms FrontierBUnique.Expr.poly_rigid_below
#print axioms FrontierBUnique.Expr.fixture_same
#print axioms FrontierBUnique.Expr.fixture_diff
#print axioms FrontierBUnique.Expr.fixture_not_rigid
#print axioms FrontierBUnique.Expr.tree_not_rigid
#print axioms FrontierBUnique.Expr.no_uniform_bound
#print axioms FrontierBUnique.rooted_seeds
#print axioms FrontierBUnique.rooted_splitAt
#print axioms FrontierBUnique.rooted_closeAt
#print axioms FrontierBUnique.rooted_step
#print axioms FrontierBUnique.rooted_exec
#print axioms FrontierBUnique.live_iff_of_receipts
#print axioms FrontierBUnique.isChild_congr
#print axioms FrontierBUnique.receipts_rigid_live
#print axioms FrontierBUnique.receipts_rigid_below
#print axioms FrontierBUnique.live_not_rigid_receipts
#print axioms FrontierBUnique.receipts_not_rigid_bonds
#print axioms FrontierBUnique.rails_compl
#print axioms FrontierBUnique.rails_rigid_drop_one
#print axioms FrontierBUnique.rails_not_rigid_inputs
#print axioms FrontierBUnique.canonLanes_rigid
#print axioms FrontierBUnique.lanes_rigid_sum_diff
#print axioms FrontierBUnique.lanes_not_rigid_diff
#print axioms FrontierBUnique.term_rigid
#print axioms FrontierBUnique.term_rigid_ae
#print axioms FrontierBUnique.term_zero_not_rigid
