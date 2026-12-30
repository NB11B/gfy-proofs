import AbcConjecture.Foundations.Tiling.ClosedArrays.Mixed
import AbcConjecture.Foundations.Tiling.ClosedArrays.Words
import AbcConjecture.Foundations.Tiling.ClosedArrays.BackwardSummation
import FanForestKnowsAt

/-!
# Frontier row 3b: fan forests and gln's tile arrays, closed arrays and gluing

gln side (imported, unmodified), under AbcConjecture/Foundations/Tiling:
* 'Fam', 'Fam.kr', 'Fam.pw', 'Fam.close', 'Fam.copied' (NodeObjects/Defs.lean), the
  operations on which 'glue' (Gluing.lean) is stated.
* 'tileAt', 'Free', 'arrayObj' (Array.lean).
* 'ClosedArrays.words' and 'ClosedArrays.sum_prod_le_pow'
  (ClosedArrays/).

Created here: reading a packet of n leaves as a one-leg tensor with n letters of mass one,
and reading gln's binary words as D/T words.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace FrontierBTiling

open Finset
open AbcFoundations.Tiling (Fam tileAt Free arrayObj tileAt_injective HasSequentialSubprobabilityBound
  orientedProduct₂)
open ShortestRouteBridge (Split Word gain nD nT gain_eq length_eq)
open FanForestKnowsAt

/-! ## 1. Product by replication versus the Kronecker product -/

/-- A packet with alphabet A, as a gln family with one leg and no hidden node. -/
def packet (A : Type) : Fam Unit Unit Unit Unit fun _ => A := fun _ _ _ => 1

/-- Total mass of a one-leg family with trivial hidden labels. -/
def mass {A : Type} [Fintype A] (S : Fam Unit Unit Unit Unit fun _ => A) : ℚ :=
  ∑ a : A, S (fun _ => ()) (fun _ => ()) fun _ => a

theorem mass_packet (n : ℕ) : mass (packet (Fin n)) = n := by simp [mass, packet]

/-- gln's Kronecker product multiplies masses, as |P ⊗ U| = |P||U| (§05). -/
theorem mass_kr (m n : ℕ) :
    ∑ a : Fin m × Fin n, (packet (Fin m)).kr (packet (Fin n)) (fun _ => ((), ())) (fun _ => ((), ()))
      (fun _ => a) = (m * n : ℚ) := by
  simp [Fam.kr, AbcFoundations.kr, packet]

/-- §03: apply the same split once to each listed socket. -/
def fill (s : Split) : Forest → List Addr → Forest
  | f, [] => f
  | f, v :: vs => fill s (splitAt f s v) vs

theorem fill_spec (s : Split) : ∀ (L : List Addr) (f : Forest), WF f → L.Nodup → (∀ v ∈ L, v ∈ f.live) →
    WF (fill s f L) ∧ count (fill s f L) = count f + L.length * s.gain ∧
      (fill s f L).fans.length = f.fans.length + L.length
  | [], f, hw, _, _ => by simp [fill, hw]
  | v :: vs, f, hw, hnd, hl => by
    have hv := hl v (by simp)
    rw [List.nodup_cons] at hnd
    obtain ⟨h1, h2, h3⟩ := fill_spec s vs (splitAt f s v) (wf_splitAt hw s hv) hnd.2 fun u hu =>
      List.mem_append_left _ ((List.mem_erase_of_ne fun (e : u = v) => hnd.1 (e ▸ hu)).2 (hl u (by simp [hu])))
    refine ⟨h1, ?_, ?_⟩
    · rw [fill, h2, count_splitAt s hv, List.length_cons]; ring
    · rw [fill, h3]; simp [splitAt]; omega

/-- Filling every socket of a forest with one split multiplies its leaf count by the arity. -/
theorem count_fill_all (s : Split) {f : Forest} (hw : WF f) :
    count (fill s f f.live) = count f * arity s := by
  rw [(fill_spec s f.live f hw hw.live_nodup fun _ h => h).2.1]
  change count f + count f * s.gain = _
  cases s <;> simp [arity, Split.gain] <;> ring

/-- The two sides agree on the count. -/
theorem fill_eq_mass_kr (s : Split) {f : Forest} (hw : WF f) :
    (count (fill s f f.live) : ℚ) =
      ∑ a : Fin (count f) × Fin (arity s), (packet (Fin (count f))).kr (packet (Fin (arity s)))
        (fun _ => ((), ())) (fun _ => ((), ())) fun _ => a := by
  rw [mass_kr, count_fill_all s hw]; push_cast; rfl

/-- §03's two products have the same count and different numbers of receipts. -/
theorem fill_not_comm :
    let a := fill .T (splitAt (seeds 1) .D 0) [1, 2]
    let b := fill .D (splitAt (seeds 1) .T 0) [1, 2, 3]
    a = prod23 ∧ b = prod32 ∧ count a = count b ∧ a.fans.length ≠ b.fans.length := by decide

/-- Mass of gln's m-th power. -/
def powMass (n m : ℕ) : ℚ :=
  ∑ a : Fin m → Fin n, (packet (Fin n)).pw m (fun _ _ => ()) (fun _ _ => ()) fun _ => a

theorem powMass_eq (n m : ℕ) : powMass n m = (n : ℚ) ^ m := by
  simp [powMass, Fam.pw, packet]

theorem mul_lt_pow {a : ℕ} (ha : 2 ≤ a) : ∀ m, 3 ≤ m → m * a < a ^ m
  | 0, h | 1, h | 2, h => absurd h (by omega)
  | 3, _ => by
    have : 4 ≤ a * a := Nat.mul_le_mul ha ha
    rw [pow_succ, pow_two]; nlinarith
  | m + 4, _ => by
    have := mul_lt_pow ha (m + 3) (by omega)
    rw [pow_succ a (m + 3)]
    have := Nat.mul_le_mul_left (a ^ (m + 3)) ha
    nlinarith

/-- Separation: m ≥ 3 copies of a donor of arity a give m·a leaves in the paper (§03) and
mass a^m in gln's power. -/
theorem replication_lt_power (s : Split) {m : ℕ} (hm : 3 ≤ m) :
    (count (fill s (seeds m) (seeds m).live) : ℚ) < powMass (arity s) m := by
  rw [count_fill_all s (wf_seeds m), powMass_eq]
  have hc : count (seeds m) = m := by simp [count, seeds]
  rw [hc]
  exact_mod_cast mul_lt_pow (a := arity s) (by cases s <;> decide) m hm

/-! ## 2. Bonding versus copying -/

/-- A bond changes neither the leaves nor the receipts. -/
theorem bond_keeps {f g : Forest} {b : Bond} (h : step f (.bond b) = some g) :
    g.live = f.live ∧ g.fans = f.fans := by
  rcases step_cases h with ⟨_, _, e, -⟩ | ⟨_, -, h1, h2, -⟩ | ⟨_, _, _, e, -⟩
  · cases e
  · exact ⟨h1, h2⟩
  · cases e

/-- gln's 'copied', the joining operation in the hypothesis of 'glue', vanishes when two
legs attached to one node carry different labels. -/
theorem copied_eq_zero {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype W] (S : Fam B Z W V X) (node : A → B)
    (x : ∀ p, AbcFoundations.Tiling.legs X (fun _ : A => Z × W) p) {a a' : A}
    (hn : node a = node a') (hx : x (.inr a) ≠ x (.inr a')) : S.copied node x = 0 := by
  unfold Fam.copied
  refine sum_eq_zero fun z _ => sum_eq_zero fun w _ => ?_
  exact ite_eq_right fun h => hx ((h a).trans (hn ▸ (h a').symm))

/-- The same for gln's unit tensor. -/
theorem unitOn_eq_zero {V A : Type} [DecidableEq A] {S : Finset V} {z : V → A} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (h : z u ≠ z v) : AbcFoundations.unitOn S z = 0 :=
  ite_eq_right fun e => h (e u hu v hv)

/-- Joining two binary legs by a unit tensor leaves mass 2, while B(P, U) keeps 4 leaves
(§05) and the two endpoints stay distinct (§04). -/
theorem bond_vs_unit :
    (∑ z : Bool → Bool, AbcFoundations.unitOn (univ : Finset Bool) z) = 2 ∧
    count (exec (seeds 4) [B_ 0 [1, 2]]) = 4 ∧ (exec (seeds 4) [B_ 0 [1, 2]]).bonds.length = 1 := by
  refine ⟨?_, by decide, by decide⟩
  have : ∀ z : Bool → Bool, AbcFoundations.unitOn (univ : Finset Bool) z = if z true = z false then 1 else 0 := by
    intro z
    unfold AbcFoundations.unitOn
    congr 1
    simp [eq_comm]
  simp only [this]
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp]
  rw [sum_boole]; norm_cast

/-! ## 3. Return versus closing -/

/-- A family with one hidden binary node. -/
def hidden (g : Bool → ℚ) : Fam Unit Bool Unit Unit fun _ => Unit := fun z _ _ => g (z ())

def closeAll (g : Bool → ℚ) : ℚ := (hidden g).close (fun _ _ => ()) (fun _ _ => 1) fun _ => ()

theorem closeAll_eq (g : Bool → ℚ) : closeAll g = g true + g false := by
  unfold closeAll Fam.close hidden
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp]
  simp

/-- Separation: closing sums the hidden labels away, so distinct families close to the
same value. -/
theorem close_not_injective : ∃ g g' : Bool → ℚ, g ≠ g' ∧ closeAll g = closeAll g' :=
  ⟨fun b => if b then 1 else 0, fun b => if b then 0 else 1,
    fun h => by simpa using congrFun h true, by simp [closeAll_eq]⟩

/-- Separation: closing accepts any selection, even the empty one, whereas Return refuses
a wrong cohort (§04). -/
theorem close_total_return_guarded :
    (hidden fun _ => 1).close (fun _ _ => ()) (fun _ _ => 0) (fun _ => ()) = 0 ∧
    step released (.ret 0 [3]) = none ∧ (step released (.ret 0 [3, 4])).isSome = true := by
  refine ⟨by simp [Fam.close], by decide, by decide⟩

/-! ## 4. The geometry of arrays versus forests -/

section Arrays
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each hidden node of an array takes one slot on each of |V| tiles. -/
def taken (m : ℕ) (p : (V → Fin m) × V) : (V → Fin (m + 1)) × V := (tileAt p.1 p.2, p.2)

theorem taken_injective (m : ℕ) : Function.Injective (taken (V := V) m) := by
  rintro ⟨q, v⟩ ⟨q', v'⟩ h
  simp only [taken, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  rw [tileAt_injective v h]

/-- The number of exposed slots of an array. -/
theorem card_free (m : ℕ) :
    Fintype.card (Free V m) + m ^ Fintype.card V * Fintype.card V =
      (m + 1) ^ Fintype.card V * Fintype.card V := by
  have e : {s : (V → Fin (m + 1)) × V // ∃ q : V → Fin m, tileAt q s.2 = s.1} ≃ (V → Fin m) × V :=
    (Equiv.ofInjective _ (taken_injective m)).trans (Equiv.subtypeEquivRight fun s => by
      constructor
      · rintro ⟨⟨q, v⟩, rfl⟩; exact ⟨q, rfl⟩
      · rintro ⟨q, hq⟩; exact ⟨(q, s.2), Prod.ext hq rfl⟩) |>.symm
  have h1 := Fintype.card_congr e
  have h2 := Fintype.card_subtype_compl fun s : (V → Fin (m + 1)) × V => ∃ q : V → Fin m, tileAt q s.2 = s.1
  have h3 := Fintype.card_subtype_le fun s : (V → Fin (m + 1)) × V => ∃ q : V → Fin m, tileAt q s.2 = s.1
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h1 h2 h3
  change Fintype.card {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, tileAt q s.2 = s.1} + _ = _
  omega

end Arrays

/-- gln's array multiplies over its (m + 1)^|V| tiles. -/
theorem arrayObj_const {V : Type} [Fintype V] [DecidableEq V] (c : ℚ) (m R : ℕ)
    (z : (V → Fin m) → (∀ _ : V, Unit) × Fin R) (w : (V → Fin m) → ∀ _ : V, Unit)
    (x : ∀ _ : Free V m, Unit × Unit) :
    arrayObj (Zi := fun _ => Unit) (Wo := fun _ => Unit) (fun _ => c) m R z w x =
      c ^ (m + 1) ^ Fintype.card V := by
  simp [arrayObj]

/-- In a well-formed forest every descent increases the address, so there are no cycles. -/
theorem desc_lt {f : Forest} (hw : WF f) {a b : Addr}
    (h : Relation.TransGen (fun u c => ∃ D, (u, D) ∈ f.fans ∧ c ∈ D) a b) : a < b := by
  induction h with
  | single h => obtain ⟨D, hD, hc⟩ := h; exact (hw.child_gt _ hD _ hc).1
  | tail _ h ih => obtain ⟨D, hD, hc⟩ := h; exact lt_trans ih (hw.child_gt _ hD _ hc).1

theorem forest_acyclic {f : Forest} (hw : WF f) (a : Addr) :
    ¬ Relation.TransGen (fun u c => ∃ D, (u, D) ∈ f.fans ∧ c ∈ D) a a :=
  fun h => lt_irrefl _ (desc_lt hw h)

/-- Separation: in gln's array with three legs and m = 2, three hidden nodes and three
tiles form a cycle. -/
theorem array_cycle :
    ∃ (a b c : Fin 3 → Fin 2) (t u w : Fin 3 → Fin 3),
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ t ≠ u ∧ u ≠ w ∧ t ≠ w ∧
      tileAt a 1 = t ∧ tileAt b 2 = t ∧ tileAt b 0 = u ∧ tileAt c 1 = u ∧
      tileAt c 2 = w ∧ tileAt a 0 = w :=
  ⟨![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![2, 1, 1], ![1, 1, 2], ![1, 2, 1], by decide⟩

/-! ## 5. Closed arrays: words grouped by count, and ordered dependence -/

/-- Read a binary word of gln as a D/T word, true ↦ T. -/
def ofBits {ν : ℕ} (σ : Fin ν → Bool) : Word := List.ofFn fun i => if σ i then .T else .D

theorem nT_ofBits {ν : ℕ} (σ : Fin ν → Bool) : nT (ofBits σ) = #{i | σ i = true} := by
  induction ν with
  | zero => rfl
  | succ ν ih =>
    have e : ofBits σ = (if σ 0 then Split.T else .D) :: ofBits (fun i => σ i.succ) := by
      simp [ofBits, List.ofFn_succ]
    rw [e, Fin.card_filter_univ_succ]
    have := ih fun i => σ i.succ
    cases h : σ 0 <;> simp [nT, this, add_comm]

theorem length_ofBits {ν : ℕ} (σ : Fin ν → Bool) : (ofBits σ).length = ν := by simp [ofBits]

/-- gln's grouping index k is the leaf gain up to the shift ν. -/
theorem gain_ofBits {ν : ℕ} (σ : Fin ν → Bool) : gain (ofBits σ) = ν + #{i | σ i = true} := by
  have h1 := gain_eq (ofBits σ)
  have h2 := length_ofBits σ
  rw [length_eq] at h2
  rw [← nT_ofBits]; omega

/-- gln's 'words' is the sum over the D/T words of length ν and gain ν + k. -/
theorem words_eq_sum_gain {V : Type} {X : V → Type} (Y E : (∀ v, X v) → ℚ) (ν k : ℕ) :
    AbcFoundations.Tiling.ClosedArrays.words Y E ν k =
      ∑ σ : Fin ν → Bool, if gain (ofBits σ) = ν + k then
        AbcFoundations.tensorProdFamily (X := fun _ => X) fun i => cond (σ i) Y E else 0 := by
  simp only [AbcFoundations.Tiling.ClosedArrays.words, gain_ofBits, Nat.add_left_cancel_iff]

/-- With constant letters, 'words' is the total weight of those D/T words. -/
theorem words_const (a b : ℚ) (ν k : ℕ) (w : Unit → Fin ν → Unit) :
    AbcFoundations.Tiling.ClosedArrays.words (fun _ => b) (fun _ => a) ν k w =
      ∑ σ : Fin ν → Bool, if nT (ofBits σ) = k then b ^ nT (ofBits σ) * a ^ nD (ofBits σ) else 0 := by
  simp only [AbcFoundations.Tiling.ClosedArrays.words, Finset.sum_apply, nT_ofBits]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · have h2 := length_ofBits σ
    rw [length_eq, nT_ofBits] at h2
    rw [show nD (ofBits σ) = #{i | ¬ σ i = true} by
      have := card_filter_add_card_filter_not (s := univ) fun i => σ i = true
      rw [card_univ, Fintype.card_fin] at this; omega]
    simp only [AbcFoundations.tensorProdFamily]
    rw [← prod_const, ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases σ i <;> simp
  · rfl

/-- gln's backward summation applied to addresses: if each of n addresses admits at most c
choices given the choices at smaller addresses, at most c^n configurations are admitted. -/
theorem count_causal {n : ℕ} {A : Type} [Fintype A] (ok : Fin n → (Fin n → A) → Prop)
    [∀ q, DecidablePred (ok q)] (c : ℕ)
    (hdep : ∀ q q' z a, q < q' → (ok q (Function.update z q' a) ↔ ok q z))
    (hc : ∀ q z, #{a | ok q (Function.update z q a)} ≤ c) :
    #{z : Fin n → A | ∀ q, ok q z} ≤ c ^ n := by
  have := AbcFoundations.Tiling.ClosedArrays.sum_prod_le_pow (fun q : Fin n => (q : ℕ))
    (fun q z => if ok q z then (1 : ℝ) else 0) (c := c) (by positivity)
    (fun q z => by split_ifs <;> norm_num)
    (fun q q' z a hne hle => by
      have : q < q' := lt_of_le_of_ne hle (Ne.symm hne)
      simp [hdep q q' z a this])
    (fun q z => by rw [sum_boole]; exact_mod_cast hc q z)
  simp only [prod_boole, mem_univ, true_implies, sum_boole, Fintype.card_fin] at this
  exact_mod_cast this

end FrontierBTiling

#print axioms FrontierBTiling.mass_packet
#print axioms FrontierBTiling.mass_kr
#print axioms FrontierBTiling.fill_spec
#print axioms FrontierBTiling.count_fill_all
#print axioms FrontierBTiling.fill_eq_mass_kr
#print axioms FrontierBTiling.fill_not_comm
#print axioms FrontierBTiling.powMass_eq
#print axioms FrontierBTiling.mul_lt_pow
#print axioms FrontierBTiling.replication_lt_power
#print axioms FrontierBTiling.bond_keeps
#print axioms FrontierBTiling.copied_eq_zero
#print axioms FrontierBTiling.unitOn_eq_zero
#print axioms FrontierBTiling.bond_vs_unit
#print axioms FrontierBTiling.closeAll_eq
#print axioms FrontierBTiling.close_not_injective
#print axioms FrontierBTiling.close_total_return_guarded
#print axioms FrontierBTiling.taken_injective
#print axioms FrontierBTiling.card_free
#print axioms FrontierBTiling.arrayObj_const
#print axioms FrontierBTiling.desc_lt
#print axioms FrontierBTiling.forest_acyclic
#print axioms FrontierBTiling.array_cycle
#print axioms FrontierBTiling.nT_ofBits
#print axioms FrontierBTiling.length_ofBits
#print axioms FrontierBTiling.gain_ofBits
#print axioms FrontierBTiling.words_eq_sum_gain
#print axioms FrontierBTiling.words_const
#print axioms FrontierBTiling.count_causal
