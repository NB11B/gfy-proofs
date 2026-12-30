import DetMapProbe

/-!
# Normal Forms and Rewrite Rules for DTBR Constructions

For each construction on the main wire domain `Hist = List Op` (shared nodes from
`DeterminationMap.Wire`, paper B-semantics nodes from `DetMapGeneral.WireG`, and
Coupling B-semantics nodes from `DetMapCoupling.WireC`), this file:

1. Classifies whether its kernel is a two-sided monoid congruence, a one-sided
   (left or right) congruence, or neither.
2. Exhibits a rewrite system (interior two-sided rules when the kernel is a
   congruence; anchored/boundary or R-free-suffix rules otherwise) and a canonical
   normal-form function `nf : Hist → Hist`.
3. Proves soundness and completeness:
     `Equiv S x y ↔ f x = f y`
   and normal-form properties (`f (nf w) = f w`, `nf (nf w) = nf w`,
   `nf x = nf y ↔ f x = f y`).
4. For `centroidC` (Coupling B-semantics), proves sound local rules AND proves
   infinite non-local arithmetic collision families showing why no simple local
   word-rewrite system is complete.

## Modeling choices (Grok Bot's choices, not in the paper or gfy-proofs)
- The rewrite-closure formalism (`CongStep`, `AnchoredStep`, `Equiv`).
- Canonical representatives when a class has multiple minimal words:
  - `Op` ordering `D < T < B < R` for `counts` and `tail`.
  - Canonical letter `D` for `len` and `splitGain`, and canonical witnesses
    for `viewsG` / `viewsC`.
-/

namespace DetMapNormal

open ReadoutHistoryBridge
open DeterminationMap (Det Same)
open DeterminationMap.Wire (Hist)
open DetMapGeneral (reduce)

/-! ## 0. Generic Congruence & Rewriting Framework -/

def IsLeftCong {α : Type} (f : Hist → α) : Prop :=
  ∀ x y u, f x = f y → f (u ++ x) = f (u ++ y)

def IsRightCong {α : Type} (f : Hist → α) : Prop :=
  ∀ x y v, f x = f y → f (x ++ v) = f (y ++ v)

def IsTwoSidedCong {α : Type} (f : Hist → α) : Prop :=
  ∀ x y u v, f x = f y → f (u ++ x ++ v) = f (u ++ y ++ v)

theorem twoSided_iff {α : Type} (f : Hist → α) :
    IsTwoSidedCong f ↔ IsLeftCong f ∧ IsRightCong f := by
  constructor
  · intro h
    refine ⟨fun x y u hxy => ?_, fun x y v hxy => ?_⟩
    · simpa using h x y u [] hxy
    · simpa using h x y [] v hxy
  · rintro ⟨hl, hr⟩ x y u v hxy
    rw [List.append_assoc, List.append_assoc]
    exact hl _ _ u (hr x y v hxy)

/-- Equivalence closure of a one-step relation on words. -/
inductive Equiv (S : Hist → Hist → Prop) : Hist → Hist → Prop
  | step {x y} : S x y → Equiv S x y
  | refl (x) : Equiv S x x
  | symm {x y} : Equiv S x y → Equiv S y x
  | trans {x y z} : Equiv S x y → Equiv S y z → Equiv S x z

theorem Equiv.sound {α : Type} {S : Hist → Hist → Prop} {f : Hist → α}
    (hs : ∀ x y, S x y → f x = f y) {x y : Hist} (h : Equiv S x y) : f x = f y := by
  induction h with
  | step hxy => exact hs _ _ hxy
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Equiv.complete_of_nf {α : Type} {S : Hist → Hist → Prop} {f : Hist → α}
    (nf : Hist → Hist)
    (hs : ∀ x y, S x y → f x = f y)
    (hto : ∀ w, Equiv S w (nf w))
    (hinj : ∀ x y, f x = f y → nf x = nf y) :
    (∀ x y, Equiv S x y ↔ f x = f y) ∧
    (∀ w, f (nf w) = f w) ∧
    (∀ w, nf (nf w) = nf w) ∧
    (∀ x y, nf x = nf y ↔ f x = f y) := by
  have hiff : ∀ x y, Equiv S x y ↔ f x = f y := by
    intro x y
    constructor
    · exact Equiv.sound hs
    · intro hxy
      exact Equiv.trans (hto x) (by rw [hinj x y hxy]; exact Equiv.symm (hto y))
  have hval : ∀ w, f (nf w) = f w := fun w => (Equiv.sound hs (hto w)).symm
  have hidemp : ∀ w, nf (nf w) = nf w := fun w => hinj _ _ (hval w)
  have hnfeq : ∀ x y, nf x = nf y ↔ f x = f y := by
    intro x y
    constructor
    · intro h; rw [← hval x, ← hval y, h]
    · exact hinj x y
  exact ⟨hiff, hval, hidemp, hnfeq⟩

abbrev Rule := Hist × Hist

/-- Unrestricted two-sided interior rewrite step from a rule list. -/
inductive CongStep (R : List Rule) : Hist → Hist → Prop
  | ctx (u v l r : Hist) : (l, r) ∈ R → CongStep R (u ++ l ++ v) (u ++ r ++ v)

theorem congStep_sound {α : Type} {R : List Rule} {f : Hist → α}
    (hc : IsTwoSidedCong f) (hr : ∀ p ∈ R, f p.1 = f p.2) :
    ∀ x y, CongStep R x y → f x = f y := by
  rintro _ _ ⟨u, v, l, r, hmem⟩
  exact hc l r u v (hr (l, r) hmem)

theorem Equiv.cong_append_left {R : List Rule} (u : Hist) {x y : Hist}
    (h : Equiv (CongStep R) x y) : Equiv (CongStep R) (u ++ x) (u ++ y) := by
  induction h with
  | step hst =>
    cases hst with
    | ctx u' v' l r hmem =>
      have e1 : u ++ (u' ++ l ++ v') = (u ++ u') ++ l ++ v' := by simp [List.append_assoc]
      have e2 : u ++ (u' ++ r ++ v') = (u ++ u') ++ r ++ v' := by simp [List.append_assoc]
      rw [e1, e2]
      exact Equiv.step (CongStep.ctx (u ++ u') v' l r hmem)
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

theorem Equiv.cong_append_right {R : List Rule} (v : Hist) {x y : Hist}
    (h : Equiv (CongStep R) x y) : Equiv (CongStep R) (x ++ v) (y ++ v) := by
  induction h with
  | step hst =>
    cases hst with
    | ctx u' v' l r hmem =>
      have e1 : (u' ++ l ++ v') ++ v = u' ++ l ++ (v' ++ v) := by simp [List.append_assoc]
      have e2 : (u' ++ r ++ v') ++ v = u' ++ r ++ (v' ++ v) := by simp [List.append_assoc]
      rw [e1, e2]
      exact Equiv.step (CongStep.ctx u' (v' ++ v) l r hmem)
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

theorem Equiv.cong_cons {R : List Rule} (a : Op) {x y : Hist}
    (h : Equiv (CongStep R) x y) : Equiv (CongStep R) (a :: x) (a :: y) := by
  simpa using Equiv.cong_append_left [a] h

theorem Equiv.cong_rule {R : List Rule} {l r : Hist} (h : (l, r) ∈ R) :
    Equiv (CongStep R) l r := by
  have := CongStep.ctx [] [] l r h
  simpa using Equiv.step this

/-- Anchored rewrite step: interior, left-boundary, right-boundary, or whole-word rules. -/
inductive AnchoredStep (R_int R_left R_right R_whole : List Rule) : Hist → Hist → Prop
  | interior (u v l r : Hist) : (l, r) ∈ R_int →
      AnchoredStep R_int R_left R_right R_whole (u ++ l ++ v) (u ++ r ++ v)
  | left (v l r : Hist) : (l, r) ∈ R_left →
      AnchoredStep R_int R_left R_right R_whole (l ++ v) (r ++ v)
  | right (u l r : Hist) : (l, r) ∈ R_right →
      AnchoredStep R_int R_left R_right R_whole (u ++ l) (u ++ r)
  | whole (l r : Hist) : (l, r) ∈ R_whole →
      AnchoredStep R_int R_left R_right R_whole l r

/-- When R_right and R_whole are empty, AnchoredStep is preserved under right-extension. -/
theorem Equiv.anchored_append_right {R_int R_left : List Rule} (v : Hist) {x y : Hist}
    (h : Equiv (AnchoredStep R_int R_left [] []) x y) :
    Equiv (AnchoredStep R_int R_left [] []) (x ++ v) (y ++ v) := by
  induction h with
  | step hst =>
    cases hst with
    | interior u' v' l r hm =>
      have e1 : (u' ++ l ++ v') ++ v = u' ++ l ++ (v' ++ v) := by simp [List.append_assoc]
      have e2 : (u' ++ r ++ v') ++ v = u' ++ r ++ (v' ++ v) := by simp [List.append_assoc]
      rw [e1, e2]
      exact Equiv.step (AnchoredStep.interior u' (v' ++ v) l r hm)
    | left v' l r hm =>
      have e1 : (l ++ v') ++ v = l ++ (v' ++ v) := by simp [List.append_assoc]
      have e2 : (r ++ v') ++ v = r ++ (v' ++ v) := by simp [List.append_assoc]
      rw [e1, e2]
      exact Equiv.step (AnchoredStep.left (v' ++ v) l r hm)
    | right _ _ _ hm => cases hm
    | whole _ _ hm => cases hm
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

/-! ## 1. Shared Two-Sided Congruence Constructions -/

/-! ### 1.1 history, trajectory, bits (empty rule set) -/

theorem history_twoSided : IsTwoSidedCong DeterminationMap.Wire.history := by
  intro x y u v h; simp [DeterminationMap.Wire.history] at h; rw [h]

theorem history_complete :
    ∀ x y, Equiv (CongStep []) x y ↔ DeterminationMap.Wire.history x = DeterminationMap.Wire.history y := by
  have h := Equiv.complete_of_nf (S := CongStep []) (f := DeterminationMap.Wire.history) id
    (fun _ _ hst => by cases hst with | ctx _ _ _ _ hm => cases hm)
    (fun w => Equiv.refl w)
    (fun _ _ h => h)
  exact h.1

theorem trajectory_complete :
    ∀ x y, Equiv (CongStep []) x y ↔ DeterminationMap.Wire.trajectory x = DeterminationMap.Wire.trajectory y := by
  intro x y
  rw [history_complete]
  constructor
  · intro h; simp [DeterminationMap.Wire.history] at h; rw [h]
  · intro h
    have := congrArg DeterminationMap.Wire.decode h
    simpa [DeterminationMap.Wire.trajectory, DeterminationMap.Wire.decode_traj,
      DeterminationMap.Wire.history] using this

theorem bits_inj {x y : Hist} (h : DeterminationMap.Wire.bits x = DeterminationMap.Wire.bits y) :
    x = y := by
  induction x generalizing y with
  | nil => cases y with | nil => rfl | cons _ _ => simp [DeterminationMap.Wire.bits] at h
  | cons a r ih =>
    cases y with
    | nil => simp [DeterminationMap.Wire.bits] at h
    | cons b s =>
      simp only [DeterminationMap.Wire.bits, List.map_cons, List.cons.injEq] at h
      have hab : a = b := by cases a <;> cases b <;> simp [AssumedCircuit.opBits] at h ⊢
      exact congrArg₂ List.cons hab (ih h.2)

theorem bits_complete :
    ∀ x y, Equiv (CongStep []) x y ↔ DeterminationMap.Wire.bits x = DeterminationMap.Wire.bits y := by
  intro x y
  rw [history_complete]
  exact ⟨fun h => by simp [DeterminationMap.Wire.history] at h; rw [h], bits_inj⟩

/-! ### Helper: countVec vs List.count -/

@[simp] theorem op_beq_iff (a b : Op) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

instance : LawfulBEq Op where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl


theorem countVec_eq_counts (w : Hist) :
    countVec w = ⟨w.count .D, w.count .T, w.count .B, w.count .R⟩ := by
  induction w with
  | nil => rfl
  | cons a r ih =>
    cases a <;>
      simp [countVec, Vec4.add, Vec4.basis, ih, List.count_cons] <;>
      omega

theorem countVec_append (u v : Hist) :
    countVec (u ++ v) = Vec4.add (countVec u) (countVec v) := by
  simp only [countVec_eq_counts, Vec4.add, List.count_append, Vec4.mk.injEq]
  omega

theorem countVec_eq_iff (x y : Hist) :
    countVec x = countVec y ↔ ∀ o : Op, x.count o = y.count o := by
  rw [countVec_eq_counts, countVec_eq_counts, Vec4.mk.injEq]
  constructor
  · rintro ⟨hd, ht, hb, hr⟩ o
    cases o <;> omega
  · intro h
    exact ⟨by exact_mod_cast h .D, by exact_mod_cast h .T,
      by exact_mod_cast h .B, by exact_mod_cast h .R⟩

/-! ### 1.2 counts and endpoint (adjacent transposition) -/

/-- All adjacent transposition rules a b ↔ b a. -/
def R_counts : List Rule :=
  ([Op.D, .T, .B, .R].flatMap fun a =>
    [Op.D, .T, .B, .R].map fun b => ([a, b], [b, a]))

theorem mem_R_counts (a b : Op) : ([a, b], [b, a]) ∈ R_counts := by
  simp only [R_counts, List.mem_flatMap, List.mem_map]
  refine ⟨a, ?_, b, ?_, rfl⟩ <;> cases a <;> cases b <;> simp

/-- Canonical normal form for counts: D^#D T^#T B^#B R^#R (Grok Bot's choice of order). -/
def nf_counts (w : Hist) : Hist :=
  List.replicate (w.count .D) .D ++
  List.replicate (w.count .T) .T ++
  List.replicate (w.count .B) .B ++
  List.replicate (w.count .R) .R

theorem counts_twoSided : IsTwoSidedCong DeterminationMap.Wire.counts := by
  intro x y u v h
  simp only [DeterminationMap.Wire.counts, countVec_append] at h ⊢
  rw [h]

theorem counts_step_sound : ∀ x y, CongStep R_counts x y →
    DeterminationMap.Wire.counts x = DeterminationMap.Wire.counts y := by
  apply congStep_sound counts_twoSided
  intro p hp
  simp only [R_counts, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨a, -, b, -, rfl⟩
  cases a <;> cases b <;> decide

theorem bubble_left (a : Op) (u : Hist) :
    Equiv (CongStep R_counts) (u ++ [a]) (a :: u) := by
  induction u with
  | nil => exact Equiv.refl [a]
  | cons b r ih =>
    have h1 : Equiv (CongStep R_counts) (b :: (r ++ [a])) (b :: a :: r) :=
      Equiv.cong_cons b ih
    have h2 : Equiv (CongStep R_counts) ([b, a] ++ r) ([a, b] ++ r) :=
      Equiv.cong_append_right r (Equiv.cong_rule (mem_R_counts b a))
    exact Equiv.trans h1 h2

theorem counts_to_nf (w : Hist) : Equiv (CongStep R_counts) w (nf_counts w) := by
  induction w with
  | nil => exact Equiv.refl []
  | cons o r ih =>
    have hstep : Equiv (CongStep R_counts) (o :: r) (o :: nf_counts r) :=
      Equiv.cong_cons o ih
    apply Equiv.trans hstep
    cases o with
    | D =>
      simp only [nf_counts, List.count_cons, op_beq_iff, decide_true, decide_false,
        ite_true, ite_false, List.replicate_succ, List.cons_append]
      exact Equiv.refl _
    | T =>
      have h1 : nf_counts (.T :: r) =
          List.replicate (r.count .D) .D ++ [.T] ++
          (List.replicate (r.count .T) .T ++ List.replicate (r.count .B) .B ++ List.replicate (r.count .R) .R) := by
        simp [nf_counts, List.count_cons, List.replicate_succ, List.append_assoc]
      rw [h1]
      have hb := Equiv.symm (bubble_left .T (List.replicate (r.count .D) .D))
      have := Equiv.cong_append_right
        (List.replicate (r.count .T) .T ++ List.replicate (r.count .B) .B ++ List.replicate (r.count .R) .R) hb
      simpa [nf_counts, List.append_assoc] using this
    | B =>
      have h1 : nf_counts (.B :: r) =
          (List.replicate (r.count .D) .D ++ List.replicate (r.count .T) .T) ++ [.B] ++
          (List.replicate (r.count .B) .B ++ List.replicate (r.count .R) .R) := by
        simp [nf_counts, List.count_cons, List.replicate_succ, List.append_assoc]
      rw [h1]
      have hb := Equiv.symm (bubble_left .B (List.replicate (r.count .D) .D ++ List.replicate (r.count .T) .T))
      have := Equiv.cong_append_right
        (List.replicate (r.count .B) .B ++ List.replicate (r.count .R) .R) hb
      simpa [nf_counts, List.append_assoc] using this
    | R =>
      have h1 : nf_counts (.R :: r) =
          (List.replicate (r.count .D) .D ++ List.replicate (r.count .T) .T ++ List.replicate (r.count .B) .B) ++ [.R] ++
          List.replicate (r.count .R) .R := by
        simp [nf_counts, List.count_cons, List.replicate_succ, List.append_assoc]
      rw [h1]
      have hb := Equiv.symm (bubble_left .R
        (List.replicate (r.count .D) .D ++ List.replicate (r.count .T) .T ++ List.replicate (r.count .B) .B))
      have := Equiv.cong_append_right (List.replicate (r.count .R) .R) hb
      simpa [nf_counts, List.append_assoc] using this

theorem counts_complete :
    (∀ x y, Equiv (CongStep R_counts) x y ↔ DeterminationMap.Wire.counts x = DeterminationMap.Wire.counts y) ∧
    (∀ w, DeterminationMap.Wire.counts (nf_counts w) = DeterminationMap.Wire.counts w) ∧
    (∀ w, nf_counts (nf_counts w) = nf_counts w) ∧
    (∀ x y, nf_counts x = nf_counts y ↔ DeterminationMap.Wire.counts x = DeterminationMap.Wire.counts y) := by
  apply Equiv.complete_of_nf nf_counts counts_step_sound counts_to_nf
  intro x y h
  have hc := (countVec_eq_iff x y).1 h
  simp only [nf_counts, hc .D, hc .T, hc .B, hc .R]

theorem endpoint_complete :
    ∀ x y, Equiv (CongStep R_counts) x y ↔ DeterminationMap.Wire.endpoint x = DeterminationMap.Wire.endpoint y := by
  intro x y
  rw [counts_complete.1]
  exact ⟨DeterminationMap.Wire.arrow_counts_endpoint x y,
    DeterminationMap.Wire.arrow_endpoint_counts x y⟩

/-! ### 1.3 len (replace every letter by D) -/

/-- Grok Bot's choice: canonical letter D. -/
def R_len : List Rule := [([.T], [.D]), ([.B], [.D]), ([.R], [.D])]

def nf_len (w : Hist) : Hist := List.replicate w.length .D

theorem len_twoSided : IsTwoSidedCong DeterminationMap.Wire.len := by
  intro x y u v h
  simp only [DeterminationMap.Wire.len, List.length_append] at h ⊢
  omega

theorem len_step_sound : ∀ x y, CongStep R_len x y →
    DeterminationMap.Wire.len x = DeterminationMap.Wire.len y := by
  apply congStep_sound len_twoSided
  intro p hp
  simp only [R_len, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

theorem len_to_nf (w : Hist) : Equiv (CongStep R_len) w (nf_len w) := by
  induction w with
  | nil => exact Equiv.refl []
  | cons a r ih =>
    have h1 : Equiv (CongStep R_len) (a :: r) (.D :: r) := by
      cases a with
      | D => exact Equiv.refl _
      | T => exact Equiv.cong_append_right r (Equiv.cong_rule (l := [.T]) (r := [.D]) (by simp [R_len]))
      | B => exact Equiv.cong_append_right r (Equiv.cong_rule (l := [.B]) (r := [.D]) (by simp [R_len]))
      | R => exact Equiv.cong_append_right r (Equiv.cong_rule (l := [.R]) (r := [.D]) (by simp [R_len]))
    exact Equiv.trans h1 (Equiv.cong_cons .D ih)

theorem len_complete :
    (∀ x y, Equiv (CongStep R_len) x y ↔ DeterminationMap.Wire.len x = DeterminationMap.Wire.len y) ∧
    (∀ w, DeterminationMap.Wire.len (nf_len w) = DeterminationMap.Wire.len w) ∧
    (∀ w, nf_len (nf_len w) = nf_len w) ∧
    (∀ x y, nf_len x = nf_len y ↔ DeterminationMap.Wire.len x = DeterminationMap.Wire.len y) := by
  apply Equiv.complete_of_nf nf_len len_step_sound len_to_nf
  intro x y h
  have hl : x.length = y.length := by simp [DeterminationMap.Wire.len] at h; exact h
  simp [nf_len, hl]

/-! ### 1.4 numD (delete T, B, R) -/

def R_numD : List Rule := [([.T], []), ([.B], []), ([.R], [])]

def nf_numD (w : Hist) : Hist := List.replicate (w.count .D) .D

theorem numD_eq_count (w : Hist) : DeterminationMap.Wire.numD w = (w.count .D : ℤ) := by
  simp [DeterminationMap.Wire.numD, countVec_eq_counts]

theorem numD_twoSided : IsTwoSidedCong DeterminationMap.Wire.numD := by
  intro x y u v h
  simp only [numD_eq_count, List.count_append] at h ⊢
  omega

theorem numD_step_sound : ∀ x y, CongStep R_numD x y →
    DeterminationMap.Wire.numD x = DeterminationMap.Wire.numD y := by
  apply congStep_sound numD_twoSided
  intro p hp
  simp only [R_numD, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

theorem numD_to_nf (w : Hist) : Equiv (CongStep R_numD) w (nf_numD w) := by
  induction w with
  | nil => exact Equiv.refl []
  | cons a r ih =>
    cases a with
    | D =>
      simpa [nf_numD, List.count_cons, List.replicate_succ] using Equiv.cong_cons .D ih
    | T =>
      have h1 : Equiv (CongStep R_numD) (.T :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_numD) (l := [.T]) (r := []) (by simp [R_numD]))
      simpa [nf_numD, List.count_cons] using Equiv.trans h1 ih
    | B =>
      have h1 : Equiv (CongStep R_numD) (.B :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_numD) (l := [.B]) (r := []) (by simp [R_numD]))
      simpa [nf_numD, List.count_cons] using Equiv.trans h1 ih
    | R =>
      have h1 : Equiv (CongStep R_numD) (.R :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_numD) (l := [.R]) (r := []) (by simp [R_numD]))
      simpa [nf_numD, List.count_cons] using Equiv.trans h1 ih

theorem numD_complete :
    (∀ x y, Equiv (CongStep R_numD) x y ↔ DeterminationMap.Wire.numD x = DeterminationMap.Wire.numD y) ∧
    (∀ w, DeterminationMap.Wire.numD (nf_numD w) = DeterminationMap.Wire.numD w) ∧
    (∀ w, nf_numD (nf_numD w) = nf_numD w) ∧
    (∀ x y, nf_numD x = nf_numD y ↔ DeterminationMap.Wire.numD x = DeterminationMap.Wire.numD y) := by
  apply Equiv.complete_of_nf nf_numD numD_step_sound numD_to_nf
  intro x y h
  have hc : x.count .D = y.count .D := by simp [numD_eq_count] at h; exact h
  simp [nf_numD, hc]

/-! ### 1.5 numT (delete D, B, R) -/

def R_numT : List Rule := [([.D], []), ([.B], []), ([.R], [])]

def nf_numT (w : Hist) : Hist := List.replicate (w.count .T) .T

theorem numT_eq_count (w : Hist) : DeterminationMap.Wire.numT w = (w.count .T : ℤ) := by
  simp [DeterminationMap.Wire.numT, countVec_eq_counts]

theorem numT_twoSided : IsTwoSidedCong DeterminationMap.Wire.numT := by
  intro x y u v h
  simp only [numT_eq_count, List.count_append] at h ⊢
  omega

theorem numT_step_sound : ∀ x y, CongStep R_numT x y →
    DeterminationMap.Wire.numT x = DeterminationMap.Wire.numT y := by
  apply congStep_sound numT_twoSided
  intro p hp
  simp only [R_numT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

theorem numT_to_nf (w : Hist) : Equiv (CongStep R_numT) w (nf_numT w) := by
  induction w with
  | nil => exact Equiv.refl []
  | cons a r ih =>
    cases a with
    | T =>
      simpa [nf_numT, List.count_cons, List.replicate_succ] using Equiv.cong_cons .T ih
    | D =>
      have h1 : Equiv (CongStep R_numT) (.D :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_numT) (l := [.D]) (r := []) (by simp [R_numT]))
      simpa [nf_numT, List.count_cons] using Equiv.trans h1 ih
    | B =>
      have h1 : Equiv (CongStep R_numT) (.B :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_numT) (l := [.B]) (r := []) (by simp [R_numT]))
      simpa [nf_numT, List.count_cons] using Equiv.trans h1 ih
    | R =>
      have h1 : Equiv (CongStep R_numT) (.R :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_numT) (l := [.R]) (r := []) (by simp [R_numT]))
      simpa [nf_numT, List.count_cons] using Equiv.trans h1 ih

theorem numT_complete :
    (∀ x y, Equiv (CongStep R_numT) x y ↔ DeterminationMap.Wire.numT x = DeterminationMap.Wire.numT y) ∧
    (∀ w, DeterminationMap.Wire.numT (nf_numT w) = DeterminationMap.Wire.numT w) ∧
    (∀ w, nf_numT (nf_numT w) = nf_numT w) ∧
    (∀ x y, nf_numT x = nf_numT y ↔ DeterminationMap.Wire.numT x = DeterminationMap.Wire.numT y) := by
  apply Equiv.complete_of_nf nf_numT numT_step_sound numT_to_nf
  intro x y h
  have hc : x.count .T = y.count .T := by simp [numT_eq_count] at h; exact h
  simp [nf_numT, hc]

/-! ### 1.6 hasD (delete T, B, R and DD → D) -/

def R_hasD : List Rule := [([.T], []), ([.B], []), ([.R], []), ([.D, .D], [.D])]

def nf_hasD (w : Hist) : Hist := if DeterminationMap.Wire.hasD w then [.D] else []

theorem hasD_eq_decide (w : Hist) :
    DeterminationMap.Wire.hasD w = decide (0 < w.count .D) := by
  simp only [DeterminationMap.Wire.hasD, ClassicalShadowsBridge.gfyViews, countVec_eq_counts]
  by_cases h : 0 < w.count .D <;> simp [h]

theorem hasD_twoSided : IsTwoSidedCong DeterminationMap.Wire.hasD := by
  intro x y u v h
  simp only [hasD_eq_decide, List.count_append, decide_eq_decide] at h ⊢
  omega

theorem hasD_step_sound : ∀ x y, CongStep R_hasD x y →
    DeterminationMap.Wire.hasD x = DeterminationMap.Wire.hasD y := by
  apply congStep_sound hasD_twoSided
  intro p hp
  simp only [R_hasD, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem hasD_to_nf (w : Hist) : Equiv (CongStep R_hasD) w (nf_hasD w) := by
  induction w with
  | nil => exact Equiv.refl []
  | cons a r ih =>
    cases a with
    | D =>
      have h1 : Equiv (CongStep R_hasD) (.D :: r) (.D :: nf_hasD r) := Equiv.cong_cons .D ih
      have htrue : DeterminationMap.Wire.hasD (.D :: r) = true := by
        simp [hasD_eq_decide, List.count_cons]
      simp only [nf_hasD, htrue, ite_true]
      by_cases hr : DeterminationMap.Wire.hasD r = true
      · simp only [nf_hasD, hr, ite_true] at h1
        exact Equiv.trans h1 (Equiv.cong_rule (l := [.D, .D]) (r := [.D]) (by simp [R_hasD]))
      · simp only [nf_hasD, hr] at h1
        exact h1
    | T =>
      have h1 : Equiv (CongStep R_hasD) (.T :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_hasD) (l := [.T]) (r := []) (by simp [R_hasD]))
      have heq : DeterminationMap.Wire.hasD (.T :: r) = DeterminationMap.Wire.hasD r := by
        simp [hasD_eq_decide, List.count_cons]
      simpa [nf_hasD, heq] using Equiv.trans h1 ih
    | B =>
      have h1 : Equiv (CongStep R_hasD) (.B :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_hasD) (l := [.B]) (r := []) (by simp [R_hasD]))
      have heq : DeterminationMap.Wire.hasD (.B :: r) = DeterminationMap.Wire.hasD r := by
        simp [hasD_eq_decide, List.count_cons]
      simpa [nf_hasD, heq] using Equiv.trans h1 ih
    | R =>
      have h1 : Equiv (CongStep R_hasD) (.R :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_hasD) (l := [.R]) (r := []) (by simp [R_hasD]))
      have heq : DeterminationMap.Wire.hasD (.R :: r) = DeterminationMap.Wire.hasD r := by
        simp [hasD_eq_decide, List.count_cons]
      simpa [nf_hasD, heq] using Equiv.trans h1 ih

theorem hasD_complete :
    (∀ x y, Equiv (CongStep R_hasD) x y ↔ DeterminationMap.Wire.hasD x = DeterminationMap.Wire.hasD y) ∧
    (∀ w, DeterminationMap.Wire.hasD (nf_hasD w) = DeterminationMap.Wire.hasD w) ∧
    (∀ w, nf_hasD (nf_hasD w) = nf_hasD w) ∧
    (∀ x y, nf_hasD x = nf_hasD y ↔ DeterminationMap.Wire.hasD x = DeterminationMap.Wire.hasD y) := by
  apply Equiv.complete_of_nf nf_hasD hasD_step_sound hasD_to_nf
  intro x y h; simp [nf_hasD, h]

/-! ### 1.7 splits (delete B, R) -/

def R_splits : List Rule := [([.B], []), ([.R], [])]

def nf_splits (w : Hist) : Hist := DeterminationMap.Wire.splits w

theorem splits_twoSided : IsTwoSidedCong DeterminationMap.Wire.splits := by
  intro x y u v h
  simp only [DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf, List.filter_append] at h ⊢
  rw [h]

theorem splits_step_sound : ∀ x y, CongStep R_splits x y →
    DeterminationMap.Wire.splits x = DeterminationMap.Wire.splits y := by
  apply congStep_sound splits_twoSided
  intro p hp
  simp only [R_splits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

theorem splits_to_nf (w : Hist) : Equiv (CongStep R_splits) w (nf_splits w) := by
  induction w with
  | nil => exact Equiv.refl []
  | cons a r ih =>
    cases a with
    | D => simpa [nf_splits, DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf] using Equiv.cong_cons .D ih
    | T => simpa [nf_splits, DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf] using Equiv.cong_cons .T ih
    | B =>
      have h1 : Equiv (CongStep R_splits) (.B :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_splits) (l := [.B]) (r := []) (by simp [R_splits]))
      simpa [nf_splits, DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf] using Equiv.trans h1 ih
    | R =>
      have h1 : Equiv (CongStep R_splits) (.R :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_splits) (l := [.R]) (r := []) (by simp [R_splits]))
      simpa [nf_splits, DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf] using Equiv.trans h1 ih

theorem splits_complete :
    (∀ x y, Equiv (CongStep R_splits) x y ↔ DeterminationMap.Wire.splits x = DeterminationMap.Wire.splits y) ∧
    (∀ w, DeterminationMap.Wire.splits (nf_splits w) = DeterminationMap.Wire.splits w) ∧
    (∀ w, nf_splits (nf_splits w) = nf_splits w) ∧
    (∀ x y, nf_splits x = nf_splits y ↔ DeterminationMap.Wire.splits x = DeterminationMap.Wire.splits y) := by
  apply Equiv.complete_of_nf nf_splits splits_step_sound splits_to_nf
  intro x y h; exact h

/-! ### 1.8 splitGain (delete B, R and T → DD) -/

/-- Grok Bot's choice: canonical letter D. -/
def R_splitGain : List Rule := [([.B], []), ([.R], []), ([.T], [.D, .D])]

def nf_splitGain (w : Hist) : Hist := List.replicate (w.count .D + 2 * w.count .T) .D

theorem splitGain_eq_counts (w : Hist) :
    DeterminationMap.Wire.splitGain w = (w.count .D : ℤ) + 2 * (w.count .T : ℤ) := by
  simp [DeterminationMap.Wire.splitGain, DeterminationMap.Wire.gainOf, countVec_eq_counts]

theorem splitGain_twoSided : IsTwoSidedCong DeterminationMap.Wire.splitGain := by
  intro x y u v h
  simp only [splitGain_eq_counts, List.count_append] at h ⊢
  omega

theorem splitGain_step_sound : ∀ x y, CongStep R_splitGain x y →
    DeterminationMap.Wire.splitGain x = DeterminationMap.Wire.splitGain y := by
  apply congStep_sound splitGain_twoSided
  intro p hp
  simp only [R_splitGain, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

theorem splitGain_to_nf (w : Hist) : Equiv (CongStep R_splitGain) w (nf_splitGain w) := by
  induction w with
  | nil => exact Equiv.refl []
  | cons a r ih =>
    cases a with
    | D =>
      have hcnt : (Op.D :: r).count .D + 2 * (Op.D :: r).count .T = (r.count .D + 2 * r.count .T) + 1 := by
        simp [List.count_cons]; omega
      rw [nf_splitGain, hcnt, List.replicate_succ]
      exact Equiv.cong_cons .D ih
    | T =>
      have h1 : Equiv (CongStep R_splitGain) (.T :: r) (.D :: .D :: r) := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_splitGain) (l := [.T]) (r := [.D, .D]) (by simp [R_splitGain]))
      have hcnt : (Op.T :: r).count .D + 2 * (Op.T :: r).count .T = (r.count .D + 2 * r.count .T) + 2 := by
        simp [List.count_cons]; omega
      rw [nf_splitGain, hcnt, List.replicate_succ, List.replicate_succ]
      exact Equiv.trans h1 (Equiv.cong_cons .D (Equiv.cong_cons .D ih))
    | B =>
      have h1 : Equiv (CongStep R_splitGain) (.B :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_splitGain) (l := [.B]) (r := []) (by simp [R_splitGain]))
      simpa [nf_splitGain, List.count_cons] using Equiv.trans h1 ih
    | R =>
      have h1 : Equiv (CongStep R_splitGain) (.R :: r) r := by
        simpa using Equiv.cong_append_right r (Equiv.cong_rule (R := R_splitGain) (l := [.R]) (r := []) (by simp [R_splitGain]))
      simpa [nf_splitGain, List.count_cons] using Equiv.trans h1 ih

theorem splitGain_complete :
    (∀ x y, Equiv (CongStep R_splitGain) x y ↔ DeterminationMap.Wire.splitGain x = DeterminationMap.Wire.splitGain y) ∧
    (∀ w, DeterminationMap.Wire.splitGain (nf_splitGain w) = DeterminationMap.Wire.splitGain w) ∧
    (∀ w, nf_splitGain (nf_splitGain w) = nf_splitGain w) ∧
    (∀ x y, nf_splitGain x = nf_splitGain y ↔ DeterminationMap.Wire.splitGain x = DeterminationMap.Wire.splitGain y) := by
  apply Equiv.complete_of_nf nf_splitGain splitGain_step_sound splitGain_to_nf
  intro x y h
  simp only [splitGain_eq_counts] at h
  have : x.count .D + 2 * x.count .T = y.count .D + 2 * y.count .T := by omega
  simp [nf_splitGain, this]

/-! ### 1.9 head (left-zero semigroup: a b → a) -/

def R_head : List Rule :=
  ([Op.D, .T, .B, .R].flatMap fun a =>
    [Op.D, .T, .B, .R].map fun b => ([a, b], [a]))

theorem mem_R_head (a b : Op) : ([a, b], [a]) ∈ R_head := by
  simp only [R_head, List.mem_flatMap, List.mem_map]
  refine ⟨a, ?_, b, ?_, rfl⟩ <;> cases a <;> cases b <;> simp

def nf_head : Hist → Hist
  | [] => []
  | a :: _ => [a]

theorem head_twoSided : IsTwoSidedCong DeterminationMap.Wire.head := by
  intro x y u v h
  cases u with
  | nil =>
    cases x with
    | nil =>
      cases y with
      | nil => rfl
      | cons _ _ => simp [DeterminationMap.Wire.head] at h
    | cons a _ =>
      cases y with
      | nil => simp [DeterminationMap.Wire.head] at h
      | cons b _ =>
        simp only [DeterminationMap.Wire.head, List.head?_cons, Option.some.injEq] at h
        simp [DeterminationMap.Wire.head, h]
  | cons c _ => simp [DeterminationMap.Wire.head]

theorem head_step_sound : ∀ x y, CongStep R_head x y →
    DeterminationMap.Wire.head x = DeterminationMap.Wire.head y := by
  apply congStep_sound head_twoSided
  intro p hp
  simp only [R_head, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨a, -, b, -, rfl⟩
  rfl

theorem head_to_nf (w : Hist) : Equiv (CongStep R_head) w (nf_head w) := by
  cases w with
  | nil => exact Equiv.refl []
  | cons a r =>
    simp only [nf_head]
    induction r with
    | nil => exact Equiv.refl [a]
    | cons c u ihu =>
      exact Equiv.trans
        (Equiv.cong_append_right u (Equiv.cong_rule (mem_R_head a c))) ihu

theorem head_complete :
    (∀ x y, Equiv (CongStep R_head) x y ↔ DeterminationMap.Wire.head x = DeterminationMap.Wire.head y) ∧
    (∀ w, DeterminationMap.Wire.head (nf_head w) = DeterminationMap.Wire.head w) ∧
    (∀ w, nf_head (nf_head w) = nf_head w) ∧
    (∀ x y, nf_head x = nf_head y ↔ DeterminationMap.Wire.head x = DeterminationMap.Wire.head y) := by
  apply Equiv.complete_of_nf nf_head head_step_sound head_to_nf
  intro x y h
  cases x <;> cases y <;> simp_all [DeterminationMap.Wire.head, nf_head]

/-! ## 2. Shared Non-Congruence Positional Constructions (startsD, tail) -/

/-! ### 2.1 startsD (left congruence, NOT right congruence) -/

theorem startsD_leftCong : IsLeftCong DeterminationMap.Wire.startsD := by
  intro x y u h
  cases u with
  | nil => exact h
  | cons a _ => simp [DeterminationMap.Wire.startsD]

theorem startsD_not_rightCong : ¬ IsRightCong DeterminationMap.Wire.startsD := by
  intro h
  have := h [] [.B] [.D] (by decide)
  revert this; decide

theorem startsD_not_twoSided : ¬ IsTwoSidedCong DeterminationMap.Wire.startsD :=
  fun h => startsD_not_rightCong ((twoSided_iff _).1 h).2

def R_startsD_whole : List Rule := [([.T], []), ([.B], []), ([.R], [])]

abbrev StartsDStep := AnchoredStep R_head [] [] R_startsD_whole

def nf_startsD (w : Hist) : Hist := if DeterminationMap.Wire.startsD w then [.D] else []

theorem startsD_step_sound : ∀ x y, StartsDStep x y →
    DeterminationMap.Wire.startsD x = DeterminationMap.Wire.startsD y := by
  rintro _ _ h
  cases h with
  | interior u v l r hm =>
    have hhead : DeterminationMap.Wire.head (u ++ l ++ v) = DeterminationMap.Wire.head (u ++ r ++ v) :=
      head_step_sound _ _ (CongStep.ctx u v l r hm)
    simp only [DeterminationMap.Wire.startsD, DeterminationMap.Wire.head] at hhead ⊢
    rw [hhead]
  | left _ _ _ hm => cases hm
  | right _ _ _ hm => cases hm
  | whole l r hm =>
    simp only [R_startsD_whole, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem cong_to_startsD {x y : Hist} (h : Equiv (CongStep R_head) x y) :
    Equiv StartsDStep x y := by
  induction h with
  | step hst =>
    cases hst with
    | ctx u v l r hm => exact Equiv.step (AnchoredStep.interior u v l r hm)
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

theorem startsD_to_nf (w : Hist) : Equiv StartsDStep w (nf_startsD w) := by
  have h1 := cong_to_startsD (head_to_nf w)
  cases w with
  | nil => exact Equiv.refl []
  | cons a r =>
    cases a with
    | D => simpa [nf_head, nf_startsD, DeterminationMap.Wire.startsD] using h1
    | T =>
      exact Equiv.trans h1 (Equiv.step (AnchoredStep.whole [.T] [] (by simp [R_startsD_whole])))
    | B =>
      exact Equiv.trans h1 (Equiv.step (AnchoredStep.whole [.B] [] (by simp [R_startsD_whole])))
    | R =>
      exact Equiv.trans h1 (Equiv.step (AnchoredStep.whole [.R] [] (by simp [R_startsD_whole])))

theorem startsD_complete :
    (∀ x y, Equiv StartsDStep x y ↔ DeterminationMap.Wire.startsD x = DeterminationMap.Wire.startsD y) ∧
    (∀ w, DeterminationMap.Wire.startsD (nf_startsD w) = DeterminationMap.Wire.startsD w) ∧
    (∀ w, nf_startsD (nf_startsD w) = nf_startsD w) ∧
    (∀ x y, nf_startsD x = nf_startsD y ↔ DeterminationMap.Wire.startsD x = DeterminationMap.Wire.startsD y) := by
  apply Equiv.complete_of_nf nf_startsD startsD_step_sound startsD_to_nf
  intro x y h; simp [nf_startsD, h]

/-! ### 2.2 tail (neither left nor right congruence) -/

theorem tail_not_leftCong : ¬ IsLeftCong DeterminationMap.Wire.tail := by
  intro h
  have := h [.D] [] [.T] (by decide)
  revert this; decide

theorem tail_not_rightCong : ¬ IsRightCong DeterminationMap.Wire.tail := by
  intro h
  have := h [.D] [] [.T] (by decide)
  revert this; decide

/-- Grok Bot's choice: Op rank D=0 < T=1 < B=2 < R=3 for canonical front-pair order. -/
def opRank : Op → ℕ
  | .D => 0 | .T => 1 | .B => 2 | .R => 3

def R_tail_whole : List Rule := [([.D], []), ([.T], []), ([.B], []), ([.R], [])]

abbrev TailStep := AnchoredStep [] R_counts [] R_tail_whole

def nf_tail : Hist → Hist
  | [] => []
  | [_] => []
  | a :: b :: r => if opRank a ≤ opRank b then a :: b :: r else b :: a :: r

theorem tail_cons_cons (a b : Op) (r : Hist) :
    DeterminationMap.Wire.tail (a :: b :: r) =
      forwardTrajectoryFrom (stepBary originBary a) (b :: r) := rfl

theorem stepBary_comm (p : BaryPoint) (a b : Op) :
    stepBary (stepBary p a) b = stepBary (stepBary p b) a := by
  cases a <;> cases b <;> simp [stepBary, Vec4.add, Vec4.basis]

theorem tail_step_sound : ∀ x y, TailStep x y →
    DeterminationMap.Wire.tail x = DeterminationMap.Wire.tail y := by
  rintro _ _ h
  cases h with
  | interior _ _ _ _ hm => cases hm
  | left v l r hm =>
    simp only [R_counts, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
    rcases hm with ⟨a, -, b, -, rfl, rfl⟩
    simp only [List.cons_append, List.nil_append, tail_cons_cons, forwardTrajectoryFrom,
      stepBary_comm originBary a b]
  | right _ _ _ hm => cases hm
  | whole l r hm =>
    simp only [R_tail_whole, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem tail_to_nf (w : Hist) : Equiv TailStep w (nf_tail w) := by
  cases w with
  | nil => exact Equiv.refl []
  | cons a r =>
    cases r with
    | nil =>
      cases a <;> exact Equiv.step (AnchoredStep.whole _ [] (by simp [R_tail_whole]))
    | cons b s =>
      simp only [nf_tail]
      split_ifs
      · exact Equiv.refl _
      · exact Equiv.step (AnchoredStep.left s [a, b] [b, a] (mem_R_counts a b))

theorem stepBary_inj {p : BaryPoint} {a b : Op} (h : stepBary p a = stepBary p b) : a = b := by
  have hs := congrArg BaryPoint.scaled h
  cases a <;> cases b <;> simp [stepBary, Vec4.add, Vec4.basis] at hs ⊢

theorem forwardTrajectoryFrom_inj {p q : BaryPoint} {r s : Hist}
    (h : forwardTrajectoryFrom p r = forwardTrajectoryFrom q s) (hpq : p = q) : r = s := by
  subst hpq
  induction r generalizing p s with
  | nil =>
    cases s with
    | nil => rfl
    | cons _ _ => simp [forwardTrajectoryFrom] at h
  | cons a r ih =>
    cases s with
    | nil => simp [forwardTrajectoryFrom] at h
    | cons b s =>
      simp only [forwardTrajectoryFrom, List.cons.injEq] at h
      have hab : a = b := stepBary_inj h.1
      subst hab
      exact congrArg (List.cons a) (ih h.2)

theorem op_add_eq_iff (a b c d : Op) :
    Vec4.add (Vec4.basis a) (Vec4.basis b) = Vec4.add (Vec4.basis c) (Vec4.basis d) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem tail_nf_inj (x y : Hist)
    (h : DeterminationMap.Wire.tail x = DeterminationMap.Wire.tail y) :
    nf_tail x = nf_tail y := by
  cases x with
  | nil =>
    cases y with
    | nil => rfl
    | cons c r =>
      cases r with
      | nil => rfl
      | cons d s => simp [DeterminationMap.Wire.tail, forwardTrajectory, forwardTrajectoryFrom] at h
  | cons a rx =>
    cases rx with
    | nil =>
      cases y with
      | nil => rfl
      | cons c r =>
        cases r with
        | nil => rfl
        | cons d s => simp [DeterminationMap.Wire.tail, forwardTrajectory, forwardTrajectoryFrom] at h
    | cons b sx =>
      cases y with
      | nil => simp [DeterminationMap.Wire.tail, forwardTrajectory, forwardTrajectoryFrom] at h
      | cons c ry =>
        cases ry with
        | nil => simp [DeterminationMap.Wire.tail, forwardTrajectory, forwardTrajectoryFrom] at h
        | cons d sy =>
          simp only [tail_cons_cons, forwardTrajectoryFrom, List.cons.injEq] at h
          have hs : sx = sy := forwardTrajectoryFrom_inj h.2 h.1
          have hvec : Vec4.add (Vec4.basis a) (Vec4.basis b) = Vec4.add (Vec4.basis c) (Vec4.basis d) := by
            have := congrArg BaryPoint.scaled h.1
            simpa [stepBary, originBary, Vec4.add, Vec4.zero] using this
          rcases (op_add_eq_iff a b c d).1 hvec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [nf_tail, hs]
          · cases a <;> cases b <;> simp [nf_tail, opRank, hs]

theorem tail_complete :
    (∀ x y, Equiv TailStep x y ↔ DeterminationMap.Wire.tail x = DeterminationMap.Wire.tail y) ∧
    (∀ w, DeterminationMap.Wire.tail (nf_tail w) = DeterminationMap.Wire.tail w) ∧
    (∀ w, nf_tail (nf_tail w) = nf_tail w) ∧
    (∀ x y, nf_tail x = nf_tail y ↔ DeterminationMap.Wire.tail x = DeterminationMap.Wire.tail y) :=
  Equiv.complete_of_nf nf_tail tail_step_sound tail_to_nf tail_nf_inj



/-! ## 3. Stack & Live-Chain Constructions (chainOfC, run, chainOf) -/

/-! ### 3.1 chainOfC (Coupling live chain: right congruence, NOT left congruence) -/

theorem runC_append (u v : Hist) :
    DetMapCoupling.runC (u ++ v) = v.foldl DetMapCoupling.stepC (DetMapCoupling.runC u) := by
  simp [DetMapCoupling.runC, List.foldl_append]

theorem chainOfC_rightCong : IsRightCong DetMapCoupling.chainOfC := by
  intro x y v h
  have hr : DetMapCoupling.runC x = DetMapCoupling.runC y := by
    have := congrArg List.reverse h
    simpa [DetMapCoupling.chainOfC] using this
  simp [DetMapCoupling.chainOfC, runC_append, hr]

theorem chainOfC_not_leftCong : ¬ IsLeftCong DetMapCoupling.chainOfC := by
  intro h
  have := h [.R] [] [.D] (by decide)
  revert this; decide

def R_chainC_int : List Rule := [([.D, .R], []), ([.B, .R], []), ([.T, .R], [])]
def R_chainC_left : List Rule := [([.R], [])]

abbrev ChainCStep := AnchoredStep R_chainC_int R_chainC_left [] []

def kindToOp : DetMapCoupling.Kind → Op
  | .D => .D | .B => .B | .T => .T

def nf_chainC (w : Hist) : Hist := (DetMapCoupling.chainOfC w).map kindToOp

theorem runC_step_int (st : List DetMapCoupling.Kind) (l r : Hist) (hm : (l, r) ∈ R_chainC_int) :
    l.foldl DetMapCoupling.stepC st = r.foldl DetMapCoupling.stepC st := by
  simp only [R_chainC_int, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [DetMapCoupling.stepC, DetMapCoupling.stepC?]

theorem chainC_step_sound : ∀ x y, ChainCStep x y →
    DetMapCoupling.chainOfC x = DetMapCoupling.chainOfC y := by
  rintro _ _ h
  cases h with
  | interior u v l r hm =>
    simp only [DetMapCoupling.chainOfC, DetMapCoupling.runC, List.foldl_append]
    rw [runC_step_int _ l r hm]
  | left v l r hm =>
    simp only [R_chainC_left, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    simp [DetMapCoupling.chainOfC, DetMapCoupling.runC,
      DetMapCoupling.stepC, DetMapCoupling.stepC?]
  | right _ _ _ hm => cases hm
  | whole _ _ hm => cases hm

theorem chainC_to_nf (w : Hist) : Equiv ChainCStep w (nf_chainC w) := by
  induction w using List.reverseRecOn with
  | nil => exact Equiv.refl []
  | append_singleton u o ih =>
    have h1 : Equiv ChainCStep (u ++ [o]) (nf_chainC u ++ [o]) :=
      Equiv.anchored_append_right [o] ih
    apply Equiv.trans h1
    cases o with
    | D =>
      have : nf_chainC (u ++ [.D]) = nf_chainC u ++ [.D] := by
        simp [nf_chainC, DetMapCoupling.chainOfC, DetMapCoupling.runC, List.foldl_append,
          DetMapCoupling.stepC, DetMapCoupling.stepC?, kindToOp]
      rw [this]; exact Equiv.refl _
    | B =>
      have : nf_chainC (u ++ [.B]) = nf_chainC u ++ [.B] := by
        simp [nf_chainC, DetMapCoupling.chainOfC, DetMapCoupling.runC, List.foldl_append,
          DetMapCoupling.stepC, DetMapCoupling.stepC?, kindToOp]
      rw [this]; exact Equiv.refl _
    | T =>
      have : nf_chainC (u ++ [.T]) = nf_chainC u ++ [.T] := by
        simp [nf_chainC, DetMapCoupling.chainOfC, DetMapCoupling.runC, List.foldl_append,
          DetMapCoupling.stepC, DetMapCoupling.stepC?, kindToOp]
      rw [this]; exact Equiv.refl _
    | R =>
      cases hst : DetMapCoupling.runC u with
      | nil =>
        have hnf1 : nf_chainC u = [] := by simp [nf_chainC, DetMapCoupling.chainOfC, hst]
        have hnf2 : nf_chainC (u ++ [.R]) = [] := by
          simp [nf_chainC, DetMapCoupling.chainOfC, runC_append, hst,
            DetMapCoupling.stepC, DetMapCoupling.stepC?]
        rw [hnf1, hnf2]
        exact Equiv.step (AnchoredStep.left [] [.R] [] (by simp [R_chainC_left]))
      | cons k rest =>
        have hnf1 : nf_chainC u = rest.reverse.map kindToOp ++ [kindToOp k] := by
          simp [nf_chainC, DetMapCoupling.chainOfC, hst]
        have hnf2 : nf_chainC (u ++ [.R]) = rest.reverse.map kindToOp := by
          simp [nf_chainC, DetMapCoupling.chainOfC, runC_append, hst,
            DetMapCoupling.stepC, DetMapCoupling.stepC?]
        rw [hnf1, hnf2, List.append_assoc]
        have hmem : ([kindToOp k, Op.R], []) ∈ R_chainC_int := by
          cases k <;> simp [kindToOp, R_chainC_int]
        have hst' := AnchoredStep.interior (R_left := R_chainC_left) (R_right := []) (R_whole := [])
          (rest.reverse.map kindToOp) [] [kindToOp k, .R] [] hmem
        simpa using Equiv.step hst'

theorem chainC_complete :
    (∀ x y, Equiv ChainCStep x y ↔ DetMapCoupling.chainOfC x = DetMapCoupling.chainOfC y) ∧
    (∀ w, DetMapCoupling.chainOfC (nf_chainC w) = DetMapCoupling.chainOfC w) ∧
    (∀ w, nf_chainC (nf_chainC w) = nf_chainC w) ∧
    (∀ x y, nf_chainC x = nf_chainC y ↔ DetMapCoupling.chainOfC x = DetMapCoupling.chainOfC y) := by
  apply Equiv.complete_of_nf nf_chainC chainC_step_sound chainC_to_nf
  intro x y h; simp [nf_chainC, h]

/-! ### 3.2 run (Paper full stack List Fan: right congruence, NOT left congruence) -/

theorem run_append (u v : Hist) :
    DetMapGeneral.run (u ++ v) = v.foldl DetMapGeneral.step (DetMapGeneral.run u) := by
  simp [DetMapGeneral.run, List.foldl_append]

theorem run_rightCong : IsRightCong DetMapGeneral.run := by
  intro x y v h
  simp [run_append, h]

theorem run_not_leftCong : ¬ IsLeftCong DetMapGeneral.run := by
  intro h
  have := h [.B] [] [.D] (by decide)
  revert this; decide

def R_run_int : List Rule :=
  [([.D, .R], []), ([.T, .R], []), ([.B, .B], [.B]), ([.B, .R], [.B])]

def R_run_left : List Rule := [([.B], []), ([.R], [])]

abbrev RunGStep := AnchoredStep R_run_int R_run_left [] []

def fanToOps : DetMapGeneral.Fan → Hist
  | ⟨false, false⟩ => [.D]
  | ⟨false, true⟩ => [.D, .B]
  | ⟨true, false⟩ => [.T]
  | ⟨true, true⟩ => [.T, .B]

def nf_run (w : Hist) : Hist := (DetMapGeneral.run w).reverse.flatMap fanToOps

theorem run_step_int (st : List DetMapGeneral.Fan) (l r : Hist) (hm : (l, r) ∈ R_run_int) :
    l.foldl DetMapGeneral.step st = r.foldl DetMapGeneral.step st := by
  simp only [R_run_int, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [DetMapGeneral.step, DetMapGeneral.step?]
  · simp [DetMapGeneral.step, DetMapGeneral.step?]
  · cases st <;> simp [DetMapGeneral.step, DetMapGeneral.step?]
  · cases st <;> simp [DetMapGeneral.step, DetMapGeneral.step?]

theorem run_step_sound : ∀ x y, RunGStep x y →
    DetMapGeneral.run x = DetMapGeneral.run y := by
  rintro _ _ h
  cases h with
  | interior u v l r hm =>
    simp only [DetMapGeneral.run, List.foldl_append]
    rw [run_step_int _ l r hm]
  | left v l r hm =>
    simp only [R_run_left, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [DetMapGeneral.run, DetMapGeneral.step, DetMapGeneral.step?]
  | right _ _ _ hm => cases hm
  | whole _ _ hm => cases hm

theorem run_to_nf (w : Hist) : Equiv RunGStep w (nf_run w) := by
  induction w using List.reverseRecOn with
  | nil => exact Equiv.refl []
  | append_singleton u o ih =>
    have h1 : Equiv RunGStep (u ++ [o]) (nf_run u ++ [o]) :=
      Equiv.anchored_append_right [o] ih
    apply Equiv.trans h1
    cases o with
    | D =>
      have : nf_run (u ++ [.D]) = nf_run u ++ [.D] := by
        simp [nf_run, run_append, DetMapGeneral.step, DetMapGeneral.step?, fanToOps]
      rw [this]; exact Equiv.refl _
    | T =>
      have : nf_run (u ++ [.T]) = nf_run u ++ [.T] := by
        simp [nf_run, run_append, DetMapGeneral.step, DetMapGeneral.step?, fanToOps]
      rw [this]; exact Equiv.refl _
    | B =>
      cases hst : DetMapGeneral.run u with
      | nil =>
        have hnf1 : nf_run u = [] := by simp [nf_run, hst]
        have hnf2 : nf_run (u ++ [.B]) = [] := by
          simp [nf_run, run_append, hst, DetMapGeneral.step, DetMapGeneral.step?]
        rw [hnf1, hnf2]
        exact Equiv.step (AnchoredStep.left [] [.B] [] (by simp [R_run_left]))
      | cons f rest =>
        rcases f with ⟨ft, fh⟩
        cases fh with
        | false =>
          have hnf1 : nf_run u = rest.reverse.flatMap fanToOps ++ (if ft then [.T] else [.D]) := by
            cases ft <;> simp [nf_run, hst, fanToOps]
          have hnf2 : nf_run (u ++ [.B]) = rest.reverse.flatMap fanToOps ++ (if ft then [.T, .B] else [.D, .B]) := by
            cases ft <;> simp [nf_run, run_append, hst, DetMapGeneral.step, DetMapGeneral.step?, fanToOps]
          rw [hnf1, hnf2]
          cases ft <;> simp [List.append_assoc] <;> exact Equiv.refl _
        | true =>
          have hnf1 : nf_run u = (rest.reverse.flatMap fanToOps ++ [if ft then .T else .D]) ++ [.B] := by
            cases ft <;> simp [nf_run, hst, fanToOps, List.append_assoc]
          have hrun : DetMapGeneral.run (u ++ [.B]) = DetMapGeneral.run u := by
            rw [run_append, hst]; rfl
          have hnf2 : nf_run (u ++ [.B]) = nf_run u := by simp [nf_run, hrun]
          rw [hnf2, hnf1, List.append_assoc]
          have hmem : ([Op.B, Op.B], [Op.B]) ∈ R_run_int := by simp [R_run_int]
          have hst' := AnchoredStep.interior (R_left := R_run_left) (R_right := []) (R_whole := [])
            (rest.reverse.flatMap fanToOps ++ [if ft then .T else .D]) [] [.B, .B] [.B] hmem
          simpa [List.append_assoc] using Equiv.step hst'
    | R =>
      cases hst : DetMapGeneral.run u with
      | nil =>
        have hnf1 : nf_run u = [] := by simp [nf_run, hst]
        have hnf2 : nf_run (u ++ [.R]) = [] := by
          simp [nf_run, run_append, hst, DetMapGeneral.step, DetMapGeneral.step?]
        rw [hnf1, hnf2]
        exact Equiv.step (AnchoredStep.left [] [.R] [] (by simp [R_run_left]))
      | cons f rest =>
        rcases f with ⟨ft, fh⟩
        cases fh with
        | false =>
          have hnf1 : nf_run u = rest.reverse.flatMap fanToOps ++ [if ft then .T else .D] := by
            cases ft <;> simp [nf_run, hst, fanToOps]
          have hnf2 : nf_run (u ++ [.R]) = rest.reverse.flatMap fanToOps := by
            simp [nf_run, run_append, hst, DetMapGeneral.step, DetMapGeneral.step?]
          rw [hnf1, hnf2, List.append_assoc]
          have hmem : ([if ft then Op.T else Op.D, Op.R], []) ∈ R_run_int := by
            cases ft <;> simp [R_run_int]
          have hst' := AnchoredStep.interior (R_left := R_run_left) (R_right := []) (R_whole := [])
            (rest.reverse.flatMap fanToOps) [] [if ft then .T else .D, .R] [] hmem
          simpa using Equiv.step hst'
        | true =>
          have hnf1 : nf_run u = (rest.reverse.flatMap fanToOps ++ [if ft then .T else .D]) ++ [.B] := by
            cases ft <;> simp [nf_run, hst, fanToOps, List.append_assoc]
          have hrun : DetMapGeneral.run (u ++ [.R]) = DetMapGeneral.run u := by
            rw [run_append, hst]; rfl
          have hnf2 : nf_run (u ++ [.R]) = nf_run u := by simp [nf_run, hrun]
          rw [hnf2, hnf1, List.append_assoc]
          have hmem : ([Op.B, Op.R], [Op.B]) ∈ R_run_int := by simp [R_run_int]
          have hst' := AnchoredStep.interior (R_left := R_run_left) (R_right := []) (R_whole := [])
            (rest.reverse.flatMap fanToOps ++ [if ft then .T else .D]) [] [.B, .R] [.B] hmem
          simpa [List.append_assoc] using Equiv.step hst'

theorem run_complete :
    (∀ x y, Equiv RunGStep x y ↔ DetMapGeneral.run x = DetMapGeneral.run y) ∧
    (∀ w, DetMapGeneral.run (nf_run w) = DetMapGeneral.run w) ∧
    (∀ w, nf_run (nf_run w) = nf_run w) ∧
    (∀ x y, nf_run x = nf_run y ↔ DetMapGeneral.run x = DetMapGeneral.run y) := by
  apply Equiv.complete_of_nf nf_run run_step_sound run_to_nf
  intro x y h; simp [nf_run, h]

/-! ### 3.3 chainOf (Paper live chain: neither left nor right congruence) -/

theorem chainG_not_leftCong : ¬ IsLeftCong DetMapGeneral.chainOf := by
  intro h
  have := h [.R] [] [.D] (by decide)
  revert this; decide

theorem chainG_not_rightCong : ¬ IsRightCong DetMapGeneral.chainOf := by
  intro h
  have := h [.D, .B] [.D] [.R] (by decide)
  revert this; decide

/-- One-step rewrite for Paper live chain: the 6 run rules plus R-free suffix B-drop. -/
inductive ChainGStep : Hist → Hist → Prop
  | runStep {x y : Hist} : RunGStep x y → ChainGStep x y
  | dropB_noR (u v : Hist) : Op.R ∉ v → ChainGStep (u ++ [.B] ++ v) (u ++ v)

def boolToOp (b : Bool) : Op := if b then .T else .D

def nf_chainG (w : Hist) : Hist := (DetMapGeneral.chainOf w).map boolToOp

/-- Without R, step only depends on the tern list (held bits never get read). -/
theorem step_noR_tern (st1 st2 : List DetMapGeneral.Fan) (o : Op) (ho : o ≠ .R)
    (h : st1.map DetMapGeneral.Fan.tern = st2.map DetMapGeneral.Fan.tern) :
    (DetMapGeneral.step st1 o).map DetMapGeneral.Fan.tern =
      (DetMapGeneral.step st2 o).map DetMapGeneral.Fan.tern := by
  cases o with
  | D => simp [DetMapGeneral.step, DetMapGeneral.step?, h]
  | T => simp [DetMapGeneral.step, DetMapGeneral.step?, h]
  | B =>
    cases st1 <;> cases st2 <;> simp [DetMapGeneral.step, DetMapGeneral.step?] at h ⊢
    exact h
  | R => exact absurd rfl ho

theorem foldl_noR_tern (v : Hist) (hv : Op.R ∉ v) (st1 st2 : List DetMapGeneral.Fan)
    (h : st1.map DetMapGeneral.Fan.tern = st2.map DetMapGeneral.Fan.tern) :
    (v.foldl DetMapGeneral.step st1).map DetMapGeneral.Fan.tern =
      (v.foldl DetMapGeneral.step st2).map DetMapGeneral.Fan.tern := by
  induction v generalizing st1 st2 with
  | nil => exact h
  | cons o r ih =>
    have ho : o ≠ .R := fun heq => hv (by simp [heq])
    have hr : Op.R ∉ r := fun hm => hv (List.mem_cons_of_mem o hm)
    exact ih hr _ _ (step_noR_tern st1 st2 o ho h)

theorem chainG_step_sound : ∀ x y, ChainGStep x y →
    DetMapGeneral.chainOf x = DetMapGeneral.chainOf y := by
  rintro _ _ h
  cases h with
  | runStep hr =>
    simp [DetMapGeneral.chainOf, run_step_sound _ _ hr]
  | dropB_noR u v hv =>
    have htern : (DetMapGeneral.step (DetMapGeneral.run u) .B).map DetMapGeneral.Fan.tern =
        (DetMapGeneral.run u).map DetMapGeneral.Fan.tern := DetMapProbe.step_B_tern _
    have hfold := foldl_noR_tern v hv _ _ htern
    simp only [DetMapGeneral.chainOf, DetMapGeneral.run, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.map_reverse] at hfold ⊢
    exact congrArg List.reverse hfold

theorem runEquiv_to_chainG {x y : Hist} (h : Equiv RunGStep x y) : Equiv ChainGStep x y := by
  induction h with
  | step hs => exact Equiv.step (ChainGStep.runStep hs)
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

theorem drop_all_B_noR (u v : Hist) (hv : Op.R ∉ v) :
    Equiv ChainGStep (u ++ v) (u ++ v.filter (fun o => decide (o ≠ .B))) := by
  induction v generalizing u with
  | nil => simpa using Equiv.refl u
  | cons o r ih =>
    have hr : Op.R ∉ r := fun hm => hv (List.mem_cons_of_mem o hm)
    cases o with
    | B =>
      have h1 : Equiv ChainGStep (u ++ [.B] ++ r) (u ++ r) :=
        Equiv.step (ChainGStep.dropB_noR u r hr)
      simpa [List.append_assoc] using Equiv.trans h1 (ih u hr)
    | D =>
      have h2 := ih (u ++ [.D]) hr
      simpa [List.append_assoc] using h2
    | T =>
      have h2 := ih (u ++ [.T]) hr
      simpa [List.append_assoc] using h2
    | R => exact absurd (List.mem_cons_self) hv

theorem nf_run_noR (w : Hist) : Op.R ∉ nf_run w := by
  simp only [nf_run, List.mem_flatMap, not_exists, not_and]
  intro f _
  rcases f with ⟨ft, fh⟩
  cases ft <;> cases fh <;> simp [fanToOps]

theorem flatMap_fanToOps_filter_B (fs : List DetMapGeneral.Fan) :
    (fs.flatMap fanToOps).filter (fun o => decide (o ≠ .B)) =
      (fs.map DetMapGeneral.Fan.tern).map boolToOp := by
  induction fs with
  | nil => rfl
  | cons f r ih =>
    rcases f with ⟨ft, fh⟩
    cases ft <;> cases fh <;> (simp only [List.flatMap_cons, fanToOps, List.map_cons, boolToOp, List.cons_append, List.nil_append, List.filter_cons]; change _ :: _ = _ :: _; exact congrArg _ ih)

theorem nf_run_filter_B (w : Hist) :
    (nf_run w).filter (fun o => decide (o ≠ .B)) = nf_chainG w :=
  flatMap_fanToOps_filter_B (DetMapGeneral.run w).reverse

theorem chainG_to_nf (w : Hist) : Equiv ChainGStep w (nf_chainG w) := by
  have h1 : Equiv ChainGStep w (nf_run w) := runEquiv_to_chainG (run_to_nf w)
  have h2 : Equiv ChainGStep ([] ++ nf_run w) ([] ++ (nf_run w).filter (fun o => decide (o ≠ .B))) :=
    drop_all_B_noR [] (nf_run w) (nf_run_noR w)
  rw [List.nil_append, List.nil_append, nf_run_filter_B] at h2
  exact Equiv.trans h1 h2

theorem chainG_complete :
    (∀ x y, Equiv ChainGStep x y ↔ DetMapGeneral.chainOf x = DetMapGeneral.chainOf y) ∧
    (∀ w, DetMapGeneral.chainOf (nf_chainG w) = DetMapGeneral.chainOf w) ∧
    (∀ w, nf_chainG (nf_chainG w) = nf_chainG w) ∧
    (∀ x y, nf_chainG x = nf_chainG y ↔ DetMapGeneral.chainOf x = DetMapGeneral.chainOf y) := by
  apply Equiv.complete_of_nf nf_chainG chainG_step_sound chainG_to_nf
  intro x y h; simp [nf_chainG, h]

/-- Connection to DetMapProbe.dropTrailB: dropTrailB is sound (special case v = [] of dropB_noR)
    but incomplete for chainOf, separated by [D, B, D] vs [D, D]. -/
theorem dropTrailB_incomplete_for_chainG :
    DetMapGeneral.chainOf [.D, .B, .D] = DetMapGeneral.chainOf [.D, .D] ∧
    DetMapProbe.dropTrailB [.D, .B, .D] ≠ DetMapProbe.dropTrailB [.D, .D] :=
  ⟨by decide, by decide⟩

/-! ## 4. Paper B-Semantics Derived Constructions (centroidG, ownerG, ratioG, viewsG) -/

/-! ### 4.1 centroidG: exact closed form, rewrite system, and complete normal form -/

theorem centroidG_not_leftCong : ¬ IsLeftCong DetMapGeneral.centroidG := by
  intro h
  have := h [.R] [] [.D] (by decide)
  revert this; decide

theorem centroidG_not_rightCong : ¬ IsRightCong DetMapGeneral.centroidG := by
  intro h
  have := h [.D, .B] [.D] [.R] (by decide)
  revert this; decide

/-- Number of leading false entries before the first true (or end of chain). -/
def leadF : List Bool → ℕ
  | [] => 0
  | false :: r => leadF r + 1
  | true :: _ => 0

theorem chain_decomp_open (ch : List Bool) (h : true ∉ ch) :
    ch = List.replicate ch.length false := by
  induction ch with
  | nil => rfl
  | cons b r ih =>
    cases b with
    | true => exact absurd List.mem_cons_self h
    | false =>
      have hr : true ∉ r := fun hm => h (List.mem_cons_of_mem false hm)
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons false) (ih hr)

theorem chain_decomp_closed (ch : List Bool) (h : true ∈ ch) :
    ∃ r, ch = List.replicate (leadF ch) false ++ true :: r := by
  induction ch with
  | nil => cases h
  | cons b r ih =>
    cases b with
    | true => exact ⟨r, rfl⟩
    | false =>
      have hr : true ∈ r := by
        rcases List.mem_cons.1 h with hc | hm
        · cases hc
        · exact hm
      obtain ⟨t, ht⟩ := ih hr
      refine ⟨t, ?_⟩
      simp only [leadF, List.replicate_succ, List.cons_append]
      exact congrArg (List.cons false) ht

theorem rawOf_open_den (m : ℕ) (p : Bool) :
    (DetMapGeneral.rawOf p (List.replicate m false)).den = 2 ^ m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    cases p <;> simp [DetMapGeneral.rawOf, List.replicate_succ, ih, Nat.pow_succ, Nat.mul_comm]

theorem centroidOfChain_open (m : ℕ) :
    DetMapGeneral.centroidOfChain (List.replicate m false) =
      DetMapGeneral.rawOf false (List.replicate m false) := by
  have hwc : (DetMapGeneral.rawOf false (List.replicate m false)).wc = 1 := by
    have := (DetMapGeneral.rawOf_inv (List.replicate m false) false).2
    simpa using this
  rcases h : DetMapGeneral.rawOf false (List.replicate m false) with ⟨a, b, c, d⟩
  rw [h] at hwc
  subst hwc
  simp [DetMapGeneral.centroidOfChain, h, DetMapGeneral.reduce_of_one]

theorem rawOf_closed_even (k : ℕ) (r : List Bool) :
    DetMapGeneral.rawOf false (List.replicate (2 * k) false ++ true :: r) =
      ⟨2 * 4 ^ k, 4 ^ k, 0, 3 * 4 ^ k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : List.replicate (2 * (k + 1)) false ++ true :: r =
        false :: false :: (List.replicate (2 * k) false ++ true :: r) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 from by omega, List.replicate_succ, List.replicate_succ]
      rfl
    rw [e]
    simp only [DetMapGeneral.rawOf, ih, Weight3.mk.injEq, Nat.pow_succ]
    refine ⟨by omega, by omega, trivial, by omega⟩

theorem reduce_mul_scale (a b d m : ℕ) (hm : 0 < m)
    (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd 0 d) = 1) :
    reduce ⟨a * m, b * m, 0, d * m⟩ = ⟨a, b, 0, d⟩ := by
  have h1 : Nat.gcd (a * m) (b * m) = Nat.gcd a b * m := Nat.gcd_mul_right a m b
  have h2 : Nat.gcd 0 (d * m) = Nat.gcd 0 d * m := by simp
  have h3 : Nat.gcd (Nat.gcd (a * m) (b * m)) (Nat.gcd 0 (d * m)) = m := by
    rw [h1, h2, Nat.gcd_mul_right, hg, Nat.one_mul]
  have hne : m ≠ 0 := Nat.ne_of_gt hm
  simp only [reduce, h3, hne, ite_false, Nat.mul_div_cancel _ hm, Nat.zero_div]

theorem centroidOfChain_closed_even (k : ℕ) (r : List Bool) :
    DetMapGeneral.centroidOfChain (List.replicate (2 * k) false ++ true :: r) = ⟨2, 1, 0, 3⟩ := by
  rw [DetMapGeneral.centroidOfChain, rawOf_closed_even]
  have h := reduce_mul_scale 2 1 3 (4 ^ k) (Nat.pos_of_ne_zero (by positivity)) (by decide)
  simpa [Nat.one_mul] using h

theorem rawOf_closed_odd (k : ℕ) (r : List Bool) :
    DetMapGeneral.rawOf false (List.replicate (2 * k + 1) false ++ true :: r) =
      ⟨4 ^ (k + 1) + 1, 2 * 4 ^ k - 1, 0, 6 * 4 ^ k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : List.replicate (2 * (k + 1) + 1) false ++ true :: r =
        false :: false :: (List.replicate (2 * k + 1) false ++ true :: r) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 from by omega,
        List.replicate_succ, List.replicate_succ]
      rfl
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    rw [e]
    simp only [DetMapGeneral.rawOf, ih, Weight3.mk.injEq, Nat.pow_succ]
    refine ⟨by omega, by omega, trivial, by omega⟩

theorem pow4_mod3 (m : ℕ) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.pow_succ]; omega

theorem pow4_mod2 (m : ℕ) (hm : 0 < m) : 4 ^ m % 2 = 0 := by
  cases m with
  | zero => omega
  | succ m => rw [Nat.pow_succ]; omega

theorem gcd_odd_closed (k : ℕ) :
    Nat.gcd (Nat.gcd (4 ^ (k + 1) + 1) (2 * 4 ^ k - 1)) (Nat.gcd 0 (6 * 4 ^ k)) = 1 := by
  set g := Nat.gcd (Nat.gcd (4 ^ (k + 1) + 1) (2 * 4 ^ k - 1)) (Nat.gcd 0 (6 * 4 ^ k))
  have hg1 : g ∣ 4 ^ (k + 1) + 1 := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hg2 : g ∣ 6 * 4 ^ k := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have h6 : g ∣ 6 := by
    have hmul1 : g ∣ 6 * (4 ^ (k + 1) + 1) := Nat.dvd_mul_left_of_dvd hg1 6
    have hmul2 : g ∣ 4 * (6 * 4 ^ k) := Nat.dvd_mul_left_of_dvd hg2 4
    have hsub : 6 * (4 ^ (k + 1) + 1) - 4 * (6 * 4 ^ k) = 6 := by
      rw [Nat.pow_succ]; omega
    rw [← hsub]
    exact Nat.dvd_sub hmul1 hmul2
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos h6 (by omega)
  have hg_le : g ≤ 6 := Nat.le_of_dvd (by omega) h6
  have hmod2 : (4 ^ (k + 1) + 1) % 2 = 1 := by
    have := pow4_mod2 (k + 1) (by omega); omega
  have hmod3 : (4 ^ (k + 1) + 1) % 3 = 2 := by
    have := pow4_mod3 (k + 1); omega
  have hnot2 : ¬ (2 ∣ g) := fun h2 => by
    have := Nat.dvd_trans h2 hg1
    omega
  have hnot3 : ¬ (3 ∣ g) := fun h3 => by
    have := Nat.dvd_trans h3 hg1
    omega
  have hdiv6 : 6 % g = 0 := Nat.mod_eq_zero_of_dvd h6
  interval_cases g <;> simp_all

theorem centroidOfChain_closed_odd (k : ℕ) (r : List Bool) :
    DetMapGeneral.centroidOfChain (List.replicate (2 * k + 1) false ++ true :: r) =
      ⟨4 ^ (k + 1) + 1, 2 * 4 ^ k - 1, 0, 6 * 4 ^ k⟩ := by
  rw [DetMapGeneral.centroidOfChain, rawOf_closed_odd]
  simp only [reduce, gcd_odd_closed k, Nat.div_one]

/-- One-step rewrite for centroidG:
    ChainGStep rules + R-free T-truncation + whole-word even-D collapse before T. -/
inductive CentroidGStep : Hist → Hist → Prop
  | chainStep {x y : Hist} : ChainGStep x y → CentroidGStep x y
  | truncT_noR (u v : Hist) : Op.R ∉ v → CentroidGStep (u ++ [.T] ++ v) (u ++ [.T])
  | evenDT (k : ℕ) : CentroidGStep (List.replicate (2 * k) .D ++ [.T]) [.T]

def nf_centroidG (w : Hist) : Hist :=
  let ch := DetMapGeneral.chainOf w
  if ch.contains true then
    if leadF ch % 2 = 0 then [.T]
    else List.replicate (leadF ch) .D ++ [.T]
  else
    List.replicate ch.length .D

theorem chainOf_noR_append (u v : Hist) (hv : Op.R ∉ v) :
    DetMapGeneral.chainOf (u ++ v) =
      DetMapGeneral.chainOf u ++ (v.filter (fun o => decide (o ≠ .B))).map (fun o => decide (o = .T)) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v o ih =>
    have hv' : Op.R ∉ v := fun hm => hv (by simp [hm])
    have ho : o ≠ .R := fun heq => hv (by simp [heq])
    rw [← List.append_assoc]
    cases o with
    | D =>
      have hch : DetMapGeneral.chainOf (u ++ v ++ [.D]) = DetMapGeneral.chainOf (u ++ v) ++ [false] := by
        simp [DetMapGeneral.chainOf, run_append, DetMapGeneral.step, DetMapGeneral.step?]
      rw [hch, ih hv']
      simp [List.filter_append, List.append_assoc]
    | T =>
      have hch : DetMapGeneral.chainOf (u ++ v ++ [.T]) = DetMapGeneral.chainOf (u ++ v) ++ [true] := by
        simp [DetMapGeneral.chainOf, run_append, DetMapGeneral.step, DetMapGeneral.step?]
      rw [hch, ih hv']
      simp [List.filter_append, List.append_assoc]
    | B =>
      have htern : (DetMapGeneral.step (DetMapGeneral.run (u ++ v)) .B).map DetMapGeneral.Fan.tern =
          (DetMapGeneral.run (u ++ v)).map DetMapGeneral.Fan.tern := DetMapProbe.step_B_tern _
      have hch : DetMapGeneral.chainOf (u ++ v ++ [.B]) = DetMapGeneral.chainOf (u ++ v) := by
        simp only [DetMapGeneral.chainOf, List.map_reverse]
        rw [run_append]
        exact congrArg List.reverse htern
      rw [hch, ih hv']
      simp [List.filter_append]
    | R => exact absurd rfl ho

theorem rawOf_append_true (p : Bool) (a b : List Bool) :
    DetMapGeneral.rawOf p (a ++ true :: b) = DetMapGeneral.rawOf p (a ++ [true]) := by
  induction a generalizing p with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | true => rfl
    | false =>
      cases p <;> simp [DetMapGeneral.rawOf, ih]

theorem centroidG_step_sound : ∀ x y, CentroidGStep x y →
    DetMapGeneral.centroidG x = DetMapGeneral.centroidG y := by
  rintro _ _ h
  cases h with
  | chainStep hc =>
    simp [DetMapGeneral.centroidG, chainG_step_sound _ _ hc]
  | truncT_noR u v hv =>
    have h1 : DetMapGeneral.chainOf (u ++ [.T] ++ v) =
        DetMapGeneral.chainOf u ++ true ::
          (v.filter (fun o => decide (o ≠ .B))).map (fun o => decide (o = .T)) := by
      rw [List.append_assoc, List.singleton_append, chainOf_noR_append u (.T :: v) (by simp [hv])]
      simp
    have h2 : DetMapGeneral.chainOf (u ++ [.T]) = DetMapGeneral.chainOf u ++ [true] := by
      rw [chainOf_noR_append u [.T] (by simp)]
      simp
    simp only [DetMapGeneral.centroidG, DetMapGeneral.centroidOfChain, h1, h2, rawOf_append_true]
  | evenDT k =>
    have hch1 : DetMapGeneral.chainOf (List.replicate (2 * k) .D ++ [.T]) =
        List.replicate (2 * k) false ++ [true] := by
      rw [DetMapGeneral.chainOf_splits _ (by simp [DetMapGeneral.onlySplits])]
      simp
    have hch2 : DetMapGeneral.chainOf [.T] = [true] := rfl
    simp only [DetMapGeneral.centroidG, hch1, hch2]
    exact centroidOfChain_closed_even k []

theorem chainGEquiv_to_centroidG {x y : Hist} (h : Equiv ChainGStep x y) :
    Equiv CentroidGStep x y := by
  induction h with
  | step hs => exact Equiv.step (CentroidGStep.chainStep hs)
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

theorem centroidG_to_nf (w : Hist) : Equiv CentroidGStep w (nf_centroidG w) := by
  have h1 : Equiv CentroidGStep w (nf_chainG w) := chainGEquiv_to_centroidG (chainG_to_nf w)
  apply Equiv.trans h1
  unfold nf_centroidG
  dsimp only
  by_cases ht : true ∈ DetMapGeneral.chainOf w
  · obtain ⟨r, hr⟩ := chain_decomp_closed _ ht
    have hnf_ch : nf_chainG w = List.replicate (leadF (DetMapGeneral.chainOf w)) .D ++ [.T] ++ r.map boolToOp := by
      unfold nf_chainG
      conv_lhs => rw [hr]
      simp [boolToOp, List.append_assoc]
    have hnoR : Op.R ∉ r.map boolToOp := by
      simp only [List.mem_map, not_exists, not_and]
      intro b _; cases b <;> simp [boolToOp]
    have htrunc : Equiv CentroidGStep (nf_chainG w) (List.replicate (leadF (DetMapGeneral.chainOf w)) .D ++ [.T]) := by
      rw [hnf_ch]
      exact Equiv.step (CentroidGStep.truncT_noR _ (r.map boolToOp) hnoR)
    have hcont : (DetMapGeneral.chainOf w).contains true = true := List.contains_iff_mem.2 ht
    simp only [hcont, ite_true]
    by_cases heven : leadF (DetMapGeneral.chainOf w) % 2 = 0
    · simp only [heven, ite_true]
      have hk : leadF (DetMapGeneral.chainOf w) = 2 * (leadF (DetMapGeneral.chainOf w) / 2) := by omega
      apply Equiv.trans htrunc
      rw [hk]
      exact Equiv.step (CentroidGStep.evenDT (leadF (DetMapGeneral.chainOf w) / 2))
    · simp only [heven, ite_false]
      exact htrunc
  · have hopen := chain_decomp_open _ ht
    have hcont : (DetMapGeneral.chainOf w).contains true = false := by
      cases hc : (DetMapGeneral.chainOf w).contains true with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.1 hc) ht
    have heq : nf_chainG w = List.replicate (DetMapGeneral.chainOf w).length .D := by
      unfold nf_chainG
      conv_lhs => rw [hopen]
      simp [boolToOp]
    simp only [hcont, Bool.false_eq_true, ite_false, heq]
    exact Equiv.refl _

theorem pow2_inj {a b : ℕ} (h : 2 ^ a = 2 ^ b) : a = b :=
  Nat.pow_right_injective (by omega) h

theorem pow4_inj {a b : ℕ} (h : 4 ^ a = 4 ^ b) : a = b :=
  Nat.pow_right_injective (by omega) h

theorem centroidG_nf_inj (x y : Hist)
    (h : DetMapGeneral.centroidG x = DetMapGeneral.centroidG y) :
    nf_centroidG x = nf_centroidG y := by
  have eval_case : ∀ w,
      (true ∉ DetMapGeneral.chainOf w ∧
        (DetMapGeneral.centroidG w).wc = 1 ∧
        (DetMapGeneral.centroidG w).den = 2 ^ (DetMapGeneral.chainOf w).length) ∨
      (true ∈ DetMapGeneral.chainOf w ∧ leadF (DetMapGeneral.chainOf w) % 2 = 0 ∧
        DetMapGeneral.centroidG w = ⟨2, 1, 0, 3⟩) ∨
      (true ∈ DetMapGeneral.chainOf w ∧ leadF (DetMapGeneral.chainOf w) % 2 = 1 ∧
        (DetMapGeneral.centroidG w).wc = 0 ∧
        (DetMapGeneral.centroidG w).den = 6 * 4 ^ (leadF (DetMapGeneral.chainOf w) / 2)) := by
    intro w
    by_cases ht : true ∈ DetMapGeneral.chainOf w
    · obtain ⟨r, hr⟩ := chain_decomp_closed _ ht
      by_cases he : leadF (DetMapGeneral.chainOf w) % 2 = 0
      · right; left
        refine ⟨ht, he, ?_⟩
        rw [DetMapGeneral.centroidG, hr, show leadF (DetMapGeneral.chainOf w) = 2 * (leadF (DetMapGeneral.chainOf w) / 2) by omega]
        exact centroidOfChain_closed_even _ r
      · right; right
        have hodd : leadF (DetMapGeneral.chainOf w) % 2 = 1 := by omega
        have hce : DetMapGeneral.centroidG w =
            ⟨4 ^ (leadF (DetMapGeneral.chainOf w) / 2 + 1) + 1,
             2 * 4 ^ (leadF (DetMapGeneral.chainOf w) / 2) - 1, 0,
             6 * 4 ^ (leadF (DetMapGeneral.chainOf w) / 2)⟩ := by
          rw [DetMapGeneral.centroidG]
          conv_lhs => rw [hr, show leadF (DetMapGeneral.chainOf w) = 2 * (leadF (DetMapGeneral.chainOf w) / 2) + 1 by omega]
          exact centroidOfChain_closed_odd _ r
        refine ⟨ht, hodd, by rw [hce], by rw [hce]⟩
    · left
      have hopen := chain_decomp_open _ ht
      have hce : DetMapGeneral.centroidG w =
          DetMapGeneral.rawOf false (List.replicate (DetMapGeneral.chainOf w).length false) := by
        rw [DetMapGeneral.centroidG]
        conv_lhs => rw [hopen]
        exact centroidOfChain_open _
      refine ⟨ht, ?_, ?_⟩
      · rw [hce]
        have := (DetMapGeneral.rawOf_inv (List.replicate (DetMapGeneral.chainOf w).length false) false).2
        simpa using this
      · rw [hce]; exact rawOf_open_den _ false
  have hwc := congrArg Weight3.wc h
  have hden := congrArg Weight3.den h
  rcases eval_case x with ⟨hx0, hxwc, hxden⟩ | ⟨hx1, hxe, hxc⟩ | ⟨hx1, hxo, hxwc, hxden⟩ <;>
  rcases eval_case y with ⟨hy0, hywc, hyden⟩ | ⟨hy1, hye, hyc⟩ | ⟨hy1, hyo, hywc, hyden⟩
  · have hlen : (DetMapGeneral.chainOf x).length = (DetMapGeneral.chainOf y).length :=
      pow2_inj (by rw [← hxden, ← hyden, hden])
    have hcx : (DetMapGeneral.chainOf x).contains true = false := by
      cases hc : (DetMapGeneral.chainOf x).contains true with
      | false => rfl | true => exact absurd (List.contains_iff_mem.1 hc) hx0
    have hcy : (DetMapGeneral.chainOf y).contains true = false := by
      cases hc : (DetMapGeneral.chainOf y).contains true with
      | false => rfl | true => exact absurd (List.contains_iff_mem.1 hc) hy0
    dsimp only [nf_centroidG]; rw [hcx, hcy, hlen]; rfl
  · rw [hyc] at hwc; dsimp at hwc; omega
  · omega
  · rw [hxc] at hwc; dsimp at hwc; omega
  · dsimp only [nf_centroidG]; rw [List.contains_iff_mem.2 hx1, List.contains_iff_mem.2 hy1]; simp [hxe, hye]
  · rw [hxc] at hden; dsimp at hden
    have h4 : 1 ≤ 4 ^ (leadF (DetMapGeneral.chainOf y) / 2) := Nat.one_le_pow _ 4 (by omega)
    omega
  · omega
  · rw [hyc] at hden; dsimp at hden
    have h4 : 1 ≤ 4 ^ (leadF (DetMapGeneral.chainOf x) / 2) := Nat.one_le_pow _ 4 (by omega)
    omega
  · have h4eq : 4 ^ (leadF (DetMapGeneral.chainOf x) / 2) = 4 ^ (leadF (DetMapGeneral.chainOf y) / 2) := by omega
    have hk : leadF (DetMapGeneral.chainOf x) / 2 = leadF (DetMapGeneral.chainOf y) / 2 := pow4_inj h4eq
    have hlf : leadF (DetMapGeneral.chainOf x) = leadF (DetMapGeneral.chainOf y) := by omega
    dsimp only [nf_centroidG]; rw [List.contains_iff_mem.2 hx1, List.contains_iff_mem.2 hy1]; simp [hxo, hlf]

theorem centroidG_complete :
    (∀ x y, Equiv CentroidGStep x y ↔ DetMapGeneral.centroidG x = DetMapGeneral.centroidG y) ∧
    (∀ w, DetMapGeneral.centroidG (nf_centroidG w) = DetMapGeneral.centroidG w) ∧
    (∀ w, nf_centroidG (nf_centroidG w) = nf_centroidG w) ∧
    (∀ x y, nf_centroidG x = nf_centroidG y ↔ DetMapGeneral.centroidG x = DetMapGeneral.centroidG y) :=
  Equiv.complete_of_nf nf_centroidG centroidG_step_sound centroidG_to_nf centroidG_nf_inj

/-! ### 4.2 ownerG (Paper owner) -/

inductive OwnerGStep : Hist → Hist → Prop
  | chainStep {x y : Hist} : ChainGStep x y → OwnerGStep x y
  | dropD_noR (u v : Hist) : Op.R ∉ v → OwnerGStep (u ++ [.D] ++ v) (u ++ v)
  | idempT_noR (u v : Hist) : Op.R ∉ v → OwnerGStep (u ++ [.T, .T] ++ v) (u ++ [.T] ++ v)

def nf_ownerG (w : Hist) : Hist := if DetMapGeneral.hasOwnerG w then [.T] else []

theorem ownerG_step_sound : ∀ x y, OwnerGStep x y →
    DetMapGeneral.ownerG x = DetMapGeneral.ownerG y := by
  rintro _ _ h
  cases h with
  | chainStep hc => simp [DetMapGeneral.ownerG, chainG_step_sound _ _ hc]
  | dropD_noR u v hv =>
    have h1 := chainOf_noR_append u (.D :: v) (by simp [hv])
    have h2 := chainOf_noR_append u v hv
    simp only [DetMapGeneral.ownerG, DetMapGeneral.ownerOfChain_eq, List.append_assoc,
      List.singleton_append] at h1 h2 ⊢
    rw [h1, h2]
    simp [List.contains_iff_mem]
  | idempT_noR u v hv =>
    have h1 := chainOf_noR_append u (.T :: .T :: v) (by simp [hv])
    have h2 := chainOf_noR_append u (.T :: v) (by simp [hv])
    simp only [DetMapGeneral.ownerG, DetMapGeneral.ownerOfChain_eq, List.append_assoc,
      List.cons_append, List.nil_append] at h1 h2 ⊢
    rw [h1, h2]
    simp [List.contains_iff_mem]

theorem chainGEquiv_to_ownerG {x y : Hist} (h : Equiv ChainGStep x y) :
    Equiv OwnerGStep x y := by
  induction h with
  | step hs => exact Equiv.step (OwnerGStep.chainStep hs)
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

theorem dt_to_ownerG_nf (u w : Hist) (hw : ∀ o ∈ w, o = .D ∨ o = .T) :
    Equiv OwnerGStep (u ++ w) (u ++ if w.contains .T then [.T] else []) := by
  induction w generalizing u with
  | nil => simpa using Equiv.refl u
  | cons a r ih =>
    have hr : ∀ o ∈ r, o = .D ∨ o = .T := fun o ho => hw o (List.mem_cons_of_mem a ho)
    have hnoR : Op.R ∉ r := fun hm => by rcases hr .R hm with h | h <;> cases h
    rcases hw a List.mem_cons_self with rfl | rfl
    · have h1 : Equiv OwnerGStep (u ++ [.D] ++ r) (u ++ r) :=
        Equiv.step (OwnerGStep.dropD_noR u r hnoR)
      simpa [List.append_assoc] using Equiv.trans h1 (ih u hr)
    · have h2 := ih (u ++ [.T]) hr
      cases hTr : r.contains .T with
      | true =>
        simp only [hTr, ite_true, List.contains_cons, op_beq_iff, decide_true, Bool.true_or] at h2 ⊢
        have h3 : Equiv OwnerGStep (u ++ [.T, .T] ++ []) (u ++ [.T] ++ []) :=
          Equiv.step (OwnerGStep.idempT_noR u [] (by simp))
        simp only [List.append_nil] at h3
        have h2' : Equiv OwnerGStep (u ++ .T :: r) (u ++ [.T, .T]) := by
          simpa [List.append_assoc] using h2
        exact Equiv.trans h2' h3
      | false =>
        simp only [hTr, Bool.false_eq_true, ite_false, List.contains_cons, op_beq_iff, decide_true,
          Bool.true_or, ite_true, List.append_nil] at h2 ⊢
        simpa [List.append_assoc] using h2

theorem ownerG_to_nf (w : Hist) : Equiv OwnerGStep w (nf_ownerG w) := by
  have h1 := chainGEquiv_to_ownerG (chainG_to_nf w)
  have hdt : ∀ o ∈ nf_chainG w, o = .D ∨ o = .T := by
    intro o ho
    simp only [nf_chainG, List.mem_map] at ho
    rcases ho with ⟨b, _, rfl⟩
    cases b <;> simp [boolToOp]
  have h2 := dt_to_ownerG_nf [] (nf_chainG w) hdt
  simp only [List.nil_append] at h2
  have hmem : (nf_chainG w).contains .T = DetMapGeneral.hasOwnerG w := by
    apply Bool.eq_iff_iff.2
    simp only [List.contains_iff_mem, nf_chainG, List.mem_map, DetMapGeneral.hasOwnerG,
      decide_eq_true_eq, ne_eq, DetMapGeneral.ownerG_eq_none_iff, not_not]
    constructor
    · rintro ⟨b, hb, hbo⟩; cases b <;> simp [boolToOp] at hbo; exact hb
    · intro ht; exact ⟨true, ht, rfl⟩
  rw [hmem] at h2
  exact Equiv.trans h1 h2

theorem ownerG_complete :
    (∀ x y, Equiv OwnerGStep x y ↔ DetMapGeneral.ownerG x = DetMapGeneral.ownerG y) ∧
    (∀ w, DetMapGeneral.ownerG (nf_ownerG w) = DetMapGeneral.ownerG w) ∧
    (∀ w, nf_ownerG (nf_ownerG w) = nf_ownerG w) ∧
    (∀ x y, nf_ownerG x = nf_ownerG y ↔ DetMapGeneral.ownerG x = DetMapGeneral.ownerG y) := by
  apply Equiv.complete_of_nf nf_ownerG ownerG_step_sound ownerG_to_nf
  intro x y h
  simp [nf_ownerG, DetMapGeneral.hasOwnerG, h]

/-! ### 4.3 ratioG (Paper ratio: exact closed-form characterization) -/

theorem rawOf_open_even (k : ℕ) :
    let v := DetMapGeneral.rawOf false (List.replicate (2 * k) false)
    v.wa = 2 * v.wb ∧ (k = 0 → v.wb = 0) ∧ (0 < k → 0 < v.wb) ∧ 0 < v.den := by
  induction k with
  | zero => simp [DetMapGeneral.rawOf]
  | succ k ih =>
    have e : List.replicate (2 * (k + 1)) false = false :: false :: List.replicate (2 * k) false := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 from by omega, List.replicate_succ, List.replicate_succ]
    rw [e]
    simp only [DetMapGeneral.rawOf] at ih ⊢
    omega

theorem rawOf_open_odd (k : ℕ) :
    let v := DetMapGeneral.rawOf false (List.replicate (2 * k + 1) false)
    v.wa = 2 * v.wb + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : List.replicate (2 * (k + 1) + 1) false = false :: false :: List.replicate (2 * k + 1) false := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 from by omega, List.replicate_succ, List.replicate_succ]
    rw [e]
    simp only [DetMapGeneral.rawOf] at ih ⊢
    omega

/-- Exact characterization of ratioG on any word. -/
theorem ratioG_iff (w : Hist) :
    DetMapGeneral.ratioG w = true ↔
      (true ∈ DetMapGeneral.chainOf w ∧ leadF (DetMapGeneral.chainOf w) % 2 = 0) ∨
      (true ∉ DetMapGeneral.chainOf w ∧ 2 ≤ (DetMapGeneral.chainOf w).length ∧
        (DetMapGeneral.chainOf w).length % 2 = 0) := by
  simp only [DetMapGeneral.ratioG, DeterminationMap.Wire.ratioOf, decide_eq_true_eq]
  by_cases ht : true ∈ DetMapGeneral.chainOf w
  · obtain ⟨r, hr⟩ := chain_decomp_closed _ ht
    by_cases he : leadF (DetMapGeneral.chainOf w) % 2 = 0
    · have hc : DetMapGeneral.centroidG w = ⟨2, 1, 0, 3⟩ := by
        rw [DetMapGeneral.centroidG, hr, show leadF (DetMapGeneral.chainOf w) = 2 * (leadF (DetMapGeneral.chainOf w) / 2) by omega]
        exact centroidOfChain_closed_even _ r
      simp [hc, ht, he]
    · have hc : DetMapGeneral.centroidG w =
          ⟨4 ^ (leadF (DetMapGeneral.chainOf w) / 2 + 1) + 1,
           2 * 4 ^ (leadF (DetMapGeneral.chainOf w) / 2) - 1, 0,
           6 * 4 ^ (leadF (DetMapGeneral.chainOf w) / 2)⟩ := by
        rw [DetMapGeneral.centroidG]
        conv_lhs => rw [hr, show leadF (DetMapGeneral.chainOf w) = 2 * (leadF (DetMapGeneral.chainOf w) / 2) + 1 by omega]
        exact centroidOfChain_closed_odd _ r
      have h4 : 1 ≤ 4 ^ (leadF (DetMapGeneral.chainOf w) / 2) := Nat.one_le_pow _ 4 (by omega)
      simp only [hc, ht, he, false_and, not_true_eq_false, and_false, or_self, iff_false]
      rintro ⟨_, heq⟩; rw [Nat.pow_succ] at heq; omega
  · have hopen := chain_decomp_open _ ht
    have hc : DetMapGeneral.centroidG w =
        DetMapGeneral.rawOf false (List.replicate (DetMapGeneral.chainOf w).length false) := by
      rw [DetMapGeneral.centroidG]
      conv_lhs => rw [hopen]
      exact centroidOfChain_open _
    by_cases he : (DetMapGeneral.chainOf w).length % 2 = 0
    · have hk : (DetMapGeneral.chainOf w).length = 2 * ((DetMapGeneral.chainOf w).length / 2) := by omega
      rw [hc]
      conv_lhs => rw [hk]
      obtain ⟨hwa, hz, hpos, _⟩ := rawOf_open_even ((DetMapGeneral.chainOf w).length / 2)
      simp only [ht, false_and, not_false_eq_true, true_and, he, and_true, false_or]
      constructor
      · intro ⟨hwb, _⟩
        by_contra hlt
        have hzero : (DetMapGeneral.chainOf w).length / 2 = 0 := by omega
        have hwb0 : (DetMapGeneral.rawOf false (List.replicate (2 * ((DetMapGeneral.chainOf w).length / 2)) false)).wb = 0 := hz hzero
        omega
      · intro hge
        exact ⟨hpos (by omega), hwa⟩
    · have hk : (DetMapGeneral.chainOf w).length = 2 * ((DetMapGeneral.chainOf w).length / 2) + 1 := by omega
      rw [hc]
      conv_lhs => rw [hk]
      have hwa := rawOf_open_odd ((DetMapGeneral.chainOf w).length / 2)
      simp only [ht, false_and, true_and, he, and_false, or_self, iff_false]
      omega

inductive RatioGStep : Hist → Hist → Prop
  | centroidStep {x y : Hist} : CentroidGStep x y → RatioGStep x y
  | evenD_pos (k : ℕ) : RatioGStep (List.replicate (2 * (k + 1)) .D) [.T]
  | oddD (k : ℕ) : RatioGStep (List.replicate (2 * k + 1) .D) []
  | oddDT (k : ℕ) : RatioGStep (List.replicate (2 * k + 1) .D ++ [.T]) []

def nf_ratioG (w : Hist) : Hist := if DetMapGeneral.ratioG w then [.T] else []

theorem ratioG_step_sound : ∀ x y, RatioGStep x y →
    DetMapGeneral.ratioG x = DetMapGeneral.ratioG y := by
  rintro _ _ h
  cases h with
  | centroidStep hc => simp [DetMapGeneral.ratioG, centroidG_step_sound _ _ hc]
  | evenD_pos k =>
    have h1 : DetMapGeneral.ratioG (List.replicate (2 * (k + 1)) .D) = true := by
      rw [ratioG_iff]
      right
      have hch : DetMapGeneral.chainOf (List.replicate (2 * (k + 1)) .D) = List.replicate (2 * (k + 1)) false := by
        rw [DetMapGeneral.chainOf_splits _ (by simp [DetMapGeneral.onlySplits])]; simp
      rw [hch]; simp
    rw [h1]; rfl
  | oddD k =>
    have h1 : DetMapGeneral.ratioG (List.replicate (2 * k + 1) .D) = false := by
      cases hr : DetMapGeneral.ratioG (List.replicate (2 * k + 1) .D) with
      | false => rfl
      | true =>
        rw [ratioG_iff] at hr
        have hch : DetMapGeneral.chainOf (List.replicate (2 * k + 1) .D) = List.replicate (2 * k + 1) false := by
          rw [DetMapGeneral.chainOf_splits _ (by simp [DetMapGeneral.onlySplits])]; simp
        rw [hch] at hr; simp at hr
    rw [h1]; rfl
  | oddDT k =>
    have h1 : DetMapGeneral.ratioG (List.replicate (2 * k + 1) .D ++ [.T]) = false := by
      cases hr : DetMapGeneral.ratioG (List.replicate (2 * k + 1) .D ++ [.T]) with
      | false => rfl
      | true =>
        rw [ratioG_iff] at hr
        have hch : DetMapGeneral.chainOf (List.replicate (2 * k + 1) .D ++ [.T]) =
            List.replicate (2 * k + 1) false ++ [true] := by
          rw [DetMapGeneral.chainOf_splits _ (by simp [DetMapGeneral.onlySplits])]; simp
        have hlf : leadF (List.replicate (2 * k + 1) false ++ [true]) = 2 * k + 1 := by
          clear hr hch
          induction (2 * k + 1) with
          | zero => rfl
          | succ n ih => simp [List.replicate_succ, leadF, ih]
        rw [hch, hlf] at hr; simp at hr
    rw [h1]; rfl

theorem centroidGEquiv_to_ratioG {x y : Hist} (h : Equiv CentroidGStep x y) :
    Equiv RatioGStep x y := by
  induction h with
  | step hs => exact Equiv.step (RatioGStep.centroidStep hs)
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

theorem ratioG_to_nf (w : Hist) : Equiv RatioGStep w (nf_ratioG w) := by
  have h1 := centroidGEquiv_to_ratioG (centroidG_to_nf w)
  apply Equiv.trans h1
  unfold nf_centroidG nf_ratioG
  dsimp only
  by_cases ht : true ∈ DetMapGeneral.chainOf w
  · have hcont : (DetMapGeneral.chainOf w).contains true = true := List.contains_iff_mem.2 ht
    simp only [hcont, ite_true]
    by_cases he : leadF (DetMapGeneral.chainOf w) % 2 = 0
    · have hr : DetMapGeneral.ratioG w = true := (ratioG_iff w).2 (Or.inl ⟨ht, he⟩)
      simp only [he, hr, ite_true]
      exact Equiv.refl _
    · have hr : DetMapGeneral.ratioG w = false := by
        cases h : DetMapGeneral.ratioG w with
        | false => rfl
        | true =>
          rcases (ratioG_iff w).1 h with ⟨_, h0⟩ | ⟨hnt, _, _⟩
          · exact absurd h0 he
          · exact absurd ht hnt
      have hodd : leadF (DetMapGeneral.chainOf w) = 2 * (leadF (DetMapGeneral.chainOf w) / 2) + 1 := by omega
      simp only [he, hr, Bool.false_eq_true, ite_false]
      rw [hodd]
      exact Equiv.step (RatioGStep.oddDT (leadF (DetMapGeneral.chainOf w) / 2))
  · have hcont : (DetMapGeneral.chainOf w).contains true = false := by
      cases hc : (DetMapGeneral.chainOf w).contains true with
      | false => rfl | true => exact absurd (List.contains_iff_mem.1 hc) ht
    simp only [hcont, Bool.false_eq_true, ite_false]
    by_cases he : (DetMapGeneral.chainOf w).length % 2 = 0
    · by_cases h0 : (DetMapGeneral.chainOf w).length = 0
      · have hr : DetMapGeneral.ratioG w = false := by
          cases h : DetMapGeneral.ratioG w with
          | false => rfl
          | true =>
            rcases (ratioG_iff w).1 h with ⟨h1, _⟩ | ⟨_, h2, _⟩
            · exact absurd h1 ht
            · omega
        simp only [h0, hr, Bool.false_eq_true, ite_false, List.replicate_zero]
        exact Equiv.refl _
      · have hr : DetMapGeneral.ratioG w = true := (ratioG_iff w).2 (Or.inr ⟨ht, by omega, he⟩)
        have hk : (DetMapGeneral.chainOf w).length = 2 * (((DetMapGeneral.chainOf w).length / 2 - 1) + 1) := by omega
        simp only [hr, ite_true]
        rw [hk]
        exact Equiv.step (RatioGStep.evenD_pos ((DetMapGeneral.chainOf w).length / 2 - 1))
    · have hr : DetMapGeneral.ratioG w = false := by
        cases h : DetMapGeneral.ratioG w with
        | false => rfl
        | true =>
          rcases (ratioG_iff w).1 h with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · exact absurd h1 ht
          · exact absurd h2 he
      have hk : (DetMapGeneral.chainOf w).length = 2 * ((DetMapGeneral.chainOf w).length / 2) + 1 := by omega
      simp only [hr, Bool.false_eq_true, ite_false]
      rw [hk]
      exact Equiv.step (RatioGStep.oddD ((DetMapGeneral.chainOf w).length / 2))

theorem ratioG_complete :
    (∀ x y, Equiv RatioGStep x y ↔ DetMapGeneral.ratioG x = DetMapGeneral.ratioG y) ∧
    (∀ w, DetMapGeneral.ratioG (nf_ratioG w) = DetMapGeneral.ratioG w) ∧
    (∀ w, nf_ratioG (nf_ratioG w) = nf_ratioG w) ∧
    (∀ x y, nf_ratioG x = nf_ratioG y ↔ DetMapGeneral.ratioG x = DetMapGeneral.ratioG y) := by
  apply Equiv.complete_of_nf nf_ratioG ratioG_step_sound ratioG_to_nf
  intro x y h; simp [nf_ratioG, h]

/-! ### 4.4 viewsG (Paper 3-bit views: exactly 6 of 8 triples reachable) -/

/-- Grok Bot's choice: canonical representative for each reachable viewsG triple. -/
def nf_viewsG (w : Hist) : Hist :=
  match DetMapGeneral.viewsG w with
  | (false, false, false) => []
  | (false, false, true)  => [.D]
  | (true,  false, true)  => [.D, .D]
  | (false, true,  true)  => [.D, .T]
  | (true,  true,  false) => [.T]
  | (true,  true,  true)  => [.D, .R, .T]
  | _                     => []

theorem mem_chainOf_false_implies_D (w : Hist) (h : false ∈ DetMapGeneral.chainOf w) :
    Op.D ∈ w := by
  have gen : ∀ (st : List DetMapGeneral.Fan) (u : Hist),
      (∀ f ∈ st, f.tern = false → False) → Op.D ∉ u →
      ∀ f ∈ u.foldl DetMapGeneral.step st, f.tern = false → False := by
    intro st u hst hu
    induction u generalizing st with
    | nil => exact hst
    | cons o r ih =>
      have ho : o ≠ .D := fun heq => hu (by simp [heq])
      have hr : Op.D ∉ r := fun hm => hu (List.mem_cons_of_mem o hm)
      apply ih _ _ hr
      cases o with
      | D => exact absurd rfl ho
      | T =>
        intro f hf hft
        rcases List.mem_cons.1 hf with rfl | hm
        · cases hft
        · exact hst f hm hft
      | B =>
        cases st with
        | nil => intro f hf; cases hf
        | cons g gs =>
          intro f hf hft
          rcases List.mem_cons.1 hf with rfl | hm
          · exact hst g List.mem_cons_self hft
          · exact hst f (List.mem_cons_of_mem g hm) hft
      | R =>
        cases st with
        | nil => intro f hf; cases hf
        | cons g gs =>
          rcases g with ⟨gt, gh⟩
          cases gh with
          | false => intro f hf hft; exact hst f (List.mem_cons_of_mem _ hf) hft
          | true => exact hst
  by_contra hnoD
  simp only [DetMapGeneral.chainOf, List.mem_map, List.mem_reverse] at h
  rcases h with ⟨f, hf, hft⟩
  exact gen [] w (fun _ h => by cases h) hnoD f hf hft

theorem viewsG_no_true_false_false (w : Hist) :
    DetMapGeneral.viewsG w ≠ (true, false, false) := by
  intro h
  simp only [DetMapGeneral.viewsG, Prod.mk.injEq] at h
  obtain ⟨hr, ho, hd⟩ := h
  have hnt : true ∉ DetMapGeneral.chainOf w := by
    simp only [DetMapGeneral.hasOwnerG, decide_eq_false_iff_not, ne_eq, not_not,
      DetMapGeneral.ownerG_eq_none_iff] at ho
    exact ho
  rcases (ratioG_iff w).1 hr with ⟨ht, _⟩ | ⟨_, hlen, _⟩
  · exact hnt ht
  · have hf : false ∈ DetMapGeneral.chainOf w := by
      have hopen := chain_decomp_open _ hnt
      have hne0 : (DetMapGeneral.chainOf w).length ≠ 0 := by omega
      rw [hopen]; exact List.mem_replicate.2 ⟨hne0, rfl⟩
    have hD : Op.D ∈ w := mem_chainOf_false_implies_D w hf
    have hcnt : 0 < w.count .D := List.count_pos_iff.2 hD
    have htrue : DeterminationMap.Wire.hasD w = true := by simp [hasD_eq_decide, hcnt]
    simp only [DeterminationMap.Wire.hasD] at htrue
    rw [hd] at htrue; cases htrue

theorem viewsG_no_false_true_false (w : Hist) :
    DetMapGeneral.viewsG w ≠ (false, true, false) := by
  intro h
  simp only [DetMapGeneral.viewsG, Prod.mk.injEq] at h
  obtain ⟨hr, ho, hd⟩ := h
  have ht : true ∈ DetMapGeneral.chainOf w := by
    simp only [DetMapGeneral.hasOwnerG, decide_eq_true_eq, ne_eq,
      DetMapGeneral.ownerG_eq_none_iff, not_not] at ho
    exact ho
  have hne : leadF (DetMapGeneral.chainOf w) % 2 ≠ 0 := fun he => by
    have := (ratioG_iff w).2 (Or.inl ⟨ht, he⟩)
    rw [hr] at this; cases this
  obtain ⟨r, hch⟩ := chain_decomp_closed _ ht
  have hpos : 0 < leadF (DetMapGeneral.chainOf w) := by omega
  have hf : false ∈ DetMapGeneral.chainOf w := by
    rw [hch]; simp [hpos.ne']
  have hD : Op.D ∈ w := mem_chainOf_false_implies_D w hf
  have hcnt : 0 < w.count .D := List.count_pos_iff.2 hD
  have htrue : DeterminationMap.Wire.hasD w = true := by simp [hasD_eq_decide, hcnt]
  simp only [DeterminationMap.Wire.hasD] at htrue
  rw [hd] at htrue; cases htrue

theorem viewsG_nf_val (w : Hist) :
    DetMapGeneral.viewsG (nf_viewsG w) = DetMapGeneral.viewsG w := by
  cases h : DetMapGeneral.viewsG w with
  | mk r o =>
    cases o with
    | mk o d =>
      cases r <;> cases o <;> cases d
      · simp [nf_viewsG, h]; decide
      · simp [nf_viewsG, h]; decide
      · exact absurd h (viewsG_no_false_true_false w)
      · simp [nf_viewsG, h]; decide
      · exact absurd h (viewsG_no_true_false_false w)
      · simp [nf_viewsG, h]; decide
      · simp [nf_viewsG, h]; decide
      · simp [nf_viewsG, h]; decide

theorem viewsG_nf_eq_iff (x y : Hist) :
    nf_viewsG x = nf_viewsG y ↔ DetMapGeneral.viewsG x = DetMapGeneral.viewsG y := by
  constructor
  · intro h; rw [← viewsG_nf_val x, ← viewsG_nf_val y, h]
  · intro h; simp [nf_viewsG, h]


/-! ## 5. Coupling B-Semantics Derived Constructions (ownerC, ratioC, viewsC, centroidC) -/

/-! ### 5.1 ownerC (Coupling owner) -/

inductive OwnerCStep : Hist → Hist → Prop
  | chainStep {x y : Hist} : ChainCStep x y → OwnerCStep x y
  | dropD_noR (u v : Hist) : Op.R ∉ v → OwnerCStep (u ++ [.D] ++ v) (u ++ v)
  | dropB_noR (u v : Hist) : Op.R ∉ v → OwnerCStep (u ++ [.B] ++ v) (u ++ v)
  | idempT_noR (u v : Hist) : Op.R ∉ v → OwnerCStep (u ++ [.T, .T] ++ v) (u ++ [.T] ++ v)

def nf_ownerC (w : Hist) : Hist := if DetMapCoupling.hasOwnerC w then [.T] else []

def opToKind : Op → DetMapCoupling.Kind
  | .D => .D | .B => .B | .T => .T | .R => .D

theorem chainOfC_noR_append (u v : Hist) (hv : Op.R ∉ v) :
    DetMapCoupling.chainOfC (u ++ v) = DetMapCoupling.chainOfC u ++ v.map opToKind := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v o ih =>
    have hv' : Op.R ∉ v := fun hm => hv (by simp [hm])
    have ho : o ≠ .R := fun heq => hv (by simp [heq])
    rw [← List.append_assoc]
    cases o with
    | D =>
      have hch : DetMapCoupling.chainOfC (u ++ v ++ [.D]) = DetMapCoupling.chainOfC (u ++ v) ++ [.D] := by
        simp [DetMapCoupling.chainOfC, runC_append, DetMapCoupling.stepC, DetMapCoupling.stepC?]
      rw [hch, ih hv']; simp [opToKind, List.append_assoc]
    | B =>
      have hch : DetMapCoupling.chainOfC (u ++ v ++ [.B]) = DetMapCoupling.chainOfC (u ++ v) ++ [.B] := by
        simp [DetMapCoupling.chainOfC, runC_append, DetMapCoupling.stepC, DetMapCoupling.stepC?]
      rw [hch, ih hv']; simp [opToKind, List.append_assoc]
    | T =>
      have hch : DetMapCoupling.chainOfC (u ++ v ++ [.T]) = DetMapCoupling.chainOfC (u ++ v) ++ [.T] := by
        simp [DetMapCoupling.chainOfC, runC_append, DetMapCoupling.stepC, DetMapCoupling.stepC?]
      rw [hch, ih hv']; simp [opToKind, List.append_assoc]
    | R => exact absurd rfl ho

theorem ownerC_step_sound : ∀ x y, OwnerCStep x y →
    DetMapCoupling.ownerC x = DetMapCoupling.ownerC y := by
  rintro _ _ h
  cases h with
  | chainStep hc => simp [DetMapCoupling.ownerC, chainC_step_sound _ _ hc]
  | dropD_noR u v hv =>
    have h1 := chainOfC_noR_append u (.D :: v) (by simp [hv])
    have h2 := chainOfC_noR_append u v hv
    simp only [DetMapCoupling.ownerC, DetMapCoupling.ownerOfChainC, List.append_assoc,
      List.singleton_append] at h1 h2 ⊢
    rw [h1, h2]; simp [opToKind, List.contains_iff_mem]
  | dropB_noR u v hv =>
    have h1 := chainOfC_noR_append u (.B :: v) (by simp [hv])
    have h2 := chainOfC_noR_append u v hv
    simp only [DetMapCoupling.ownerC, DetMapCoupling.ownerOfChainC, List.append_assoc,
      List.singleton_append] at h1 h2 ⊢
    rw [h1, h2]; simp [opToKind, List.contains_iff_mem]
  | idempT_noR u v hv =>
    have h1 := chainOfC_noR_append u (.T :: .T :: v) (by simp [hv])
    have h2 := chainOfC_noR_append u (.T :: v) (by simp [hv])
    simp only [DetMapCoupling.ownerC, DetMapCoupling.ownerOfChainC, List.append_assoc,
      List.cons_append, List.nil_append] at h1 h2 ⊢
    rw [h1, h2]; simp [opToKind, List.contains_iff_mem]

theorem chainCEquiv_to_ownerC {x y : Hist} (h : Equiv ChainCStep x y) :
    Equiv OwnerCStep x y := by
  induction h with
  | step hs => exact Equiv.step (OwnerCStep.chainStep hs)
  | refl _ => exact Equiv.refl _
  | symm _ ih => exact Equiv.symm ih
  | trans _ _ ih1 ih2 => exact Equiv.trans ih1 ih2

theorem noR_to_ownerC_nf (u w : Hist) (hw : Op.R ∉ w) :
    Equiv OwnerCStep (u ++ w) (u ++ if w.contains .T then [.T] else []) := by
  induction w generalizing u with
  | nil => simpa using Equiv.refl u
  | cons a r ih =>
    have hr : Op.R ∉ r := fun hm => hw (List.mem_cons_of_mem a hm)
    cases a with
    | D =>
      have h1 : Equiv OwnerCStep (u ++ [.D] ++ r) (u ++ r) :=
        Equiv.step (OwnerCStep.dropD_noR u r hr)
      simpa [List.append_assoc] using Equiv.trans h1 (ih u hr)
    | B =>
      have h1 : Equiv OwnerCStep (u ++ [.B] ++ r) (u ++ r) :=
        Equiv.step (OwnerCStep.dropB_noR u r hr)
      simpa [List.append_assoc] using Equiv.trans h1 (ih u hr)
    | T =>
      have h2 := ih (u ++ [.T]) hr
      cases hTr : r.contains .T with
      | true =>
        simp only [hTr, ite_true, List.contains_cons, op_beq_iff, decide_true, Bool.true_or] at h2 ⊢
        have h3 : Equiv OwnerCStep (u ++ [.T, .T] ++ []) (u ++ [.T] ++ []) :=
          Equiv.step (OwnerCStep.idempT_noR u [] (by simp))
        simp only [List.append_nil] at h3
        have h2' : Equiv OwnerCStep (u ++ .T :: r) (u ++ [.T, .T]) := by
          simpa [List.append_assoc] using h2
        exact Equiv.trans h2' h3
      | false =>
        simp only [hTr, Bool.false_eq_true, ite_false, List.contains_cons, op_beq_iff, decide_true,
          Bool.true_or, ite_true, List.append_nil] at h2 ⊢
        simpa [List.append_assoc] using h2
    | R => exact absurd List.mem_cons_self hw

theorem ownerC_to_nf (w : Hist) : Equiv OwnerCStep w (nf_ownerC w) := by
  have h1 := chainCEquiv_to_ownerC (chainC_to_nf w)
  have hnoR : Op.R ∉ nf_chainC w := by
    simp only [nf_chainC, List.mem_map, not_exists, not_and]
    intro k _; cases k <;> simp [kindToOp]
  have h2 := noR_to_ownerC_nf [] (nf_chainC w) hnoR
  simp only [List.nil_append] at h2
  have hmem : (nf_chainC w).contains .T = DetMapCoupling.hasOwnerC w := by
    apply Bool.eq_iff_iff.2
    simp only [List.contains_iff_mem, nf_chainC, List.mem_map, DetMapCoupling.hasOwnerC,
      decide_eq_true_eq, ne_eq, DetMapCoupling.ownerC_eq_none_iff, not_not]
    constructor
    · rintro ⟨k, hk, hko⟩; cases k <;> simp [kindToOp] at hko; exact hk
    · intro ht; exact ⟨.T, ht, rfl⟩
  rw [hmem] at h2
  exact Equiv.trans h1 h2

theorem ownerC_complete :
    (∀ x y, Equiv OwnerCStep x y ↔ DetMapCoupling.ownerC x = DetMapCoupling.ownerC y) ∧
    (∀ w, DetMapCoupling.ownerC (nf_ownerC w) = DetMapCoupling.ownerC w) ∧
    (∀ w, nf_ownerC (nf_ownerC w) = nf_ownerC w) ∧
    (∀ x y, nf_ownerC x = nf_ownerC y ↔ DetMapCoupling.ownerC x = DetMapCoupling.ownerC y) := by
  apply Equiv.complete_of_nf nf_ownerC ownerC_step_sound ownerC_to_nf
  intro x y h
  simp [nf_ownerC, DetMapCoupling.hasOwnerC, h]

/-! ### 5.2 ratioC (Coupling ratio: invariant proving any non-leading B kills ratioC) -/

/-- The invariant preserved by every evalStep once a non-leading B has occurred. -/
def RatioKilled (s : DetMapCoupling.CState) : Prop :=
  0 < s.w.wa ∧ s.w.wa + (if s.p then 0 else s.w.wc) < 2 * s.w.wb

theorem evalStep_preserves_ratioKilled (s : DetMapCoupling.CState) (k : DetMapCoupling.Kind)
    (h : RatioKilled s) : RatioKilled (DetMapCoupling.evalStep s k) := by
  unfold DetMapCoupling.evalStep
  by_cases h0 : s.w.wc = 0
  · simp [h0, h]
  · simp only [h0, ite_false]
    cases k with
    | D =>
      cases hp : s.p <;> simp only [RatioKilled, hp, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> exact ⟨by omega, by omega⟩
    | B =>
      have ha : s.w.wa ≠ 0 := by have := h.1; omega
      simp only [ha, ite_false, RatioKilled] at h ⊢
      cases hp : s.p <;> simp only [hp, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> exact ⟨by omega, by omega⟩
    | T =>
      simp only [RatioKilled] at h ⊢
      cases hp : s.p <;> simp only [hp, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> exact ⟨by omega, by omega⟩

theorem foldl_evalStep_preserves_ratioKilled (ch : List DetMapCoupling.Kind)
    (s : DetMapCoupling.CState) (h : RatioKilled s) :
    RatioKilled (ch.foldl DetMapCoupling.evalStep s) := by
  induction ch generalizing s with
  | nil => exact h
  | cons k r ih => exact ih _ (evalStep_preserves_ratioKilled s k h)

/-- Evaluating a pure D-chain of length n in Coupling semantics. -/
theorem evalChain_repD_even (k : ℕ) :
    let s := DetMapCoupling.evalChain (List.replicate (2 * k) .D)
    s.p = false ∧ s.w.wc = 1 ∧ s.w.wa = 2 * s.w.wb ∧
    (k = 0 → s.w.wb = 0) ∧ (0 < k → 0 < s.w.wb) ∧ 0 < s.w.den := by
  induction k with
  | zero => simp [DetMapCoupling.evalChain]
  | succ k ih =>
    have e : List.replicate (2 * (k + 1)) DetMapCoupling.Kind.D =
        List.replicate (2 * k) .D ++ [.D, .D] := by
      rw [show 2 * (k + 1) = 2 * k + 2 from by omega, List.replicate_add]; rfl
    simp only [DetMapCoupling.evalChain, e, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases ih with ⟨hp, hwc, hwa, hz, hpos, hden⟩
    simp only [DetMapCoupling.evalChain] at hp hwc hwa hz hpos hden
    set s := (List.replicate (2 * k) DetMapCoupling.Kind.D).foldl DetMapCoupling.evalStep ⟨⟨0, 0, 1, 1⟩, false⟩
    simp only [DetMapCoupling.evalStep, hwc, Nat.one_ne_zero, ite_false, hp, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_true]
    exact ⟨trivial, trivial, by omega, fun h => by omega, fun _ => by omega, by omega⟩

theorem evalChain_repD_odd (k : ℕ) :
    let s := DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D)
    s.p = true ∧ s.w.wc = 1 ∧ s.w.wa = 2 * s.w.wb + 1 ∧ 0 < s.w.wa ∧ 0 < s.w.den := by
  have e : List.replicate (2 * k + 1) DetMapCoupling.Kind.D =
      List.replicate (2 * k) .D ++ [.D] := by
    rw [List.replicate_add]; rfl
  simp only [DetMapCoupling.evalChain, e, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨hp, hwc, hwa, _, _, hden⟩ := evalChain_repD_even k
  simp only [DetMapCoupling.evalChain] at hp hwc hwa hden
  simp only [DetMapCoupling.evalStep, hwc, Nat.one_ne_zero, ite_false, hp, Bool.not_false, ite_true]
  exact ⟨trivial, trivial, by omega, by omega, by omega⟩

/-- Replace a leading B with D (leaving all other letters unchanged). -/
def normLeadB : List DetMapCoupling.Kind → List DetMapCoupling.Kind
  | .B :: r => .D :: r
  | ch => ch

theorem evalChain_normLeadB (ch : List DetMapCoupling.Kind) :
    DetMapCoupling.evalChain (normLeadB ch) = DetMapCoupling.evalChain ch := by
  cases ch with
  | nil => rfl
  | cons k r => cases k <;> rfl

/-- Whether a Coupling chain (after normalizing leading B → D) has ratioC = true:
    either it starts with T, or starts with 2k ≥ 2 D's followed by [] or T :: _. -/
def isRatioCChain : List DetMapCoupling.Kind → Bool
  | [] => false
  | .T :: _ => true
  | .D :: .D :: [] => true
  | .D :: .D :: .T :: _ => true
  | .D :: .D :: r => isRatioCChain r
  | _ => false

theorem isRatioCChain_spec (ch : List DetMapCoupling.Kind) :
    isRatioCChain ch = true ↔
      (∃ k r, ch = List.replicate (2 * k) .D ++ .T :: r) ∨
      (∃ k, ch = List.replicate (2 * (k + 1)) .D) := by
  constructor
  · intro h
    match ch with
    | [] => simp [isRatioCChain] at h
    | .T :: r => exact Or.inl ⟨0, r, rfl⟩
    | .B :: _ => simp [isRatioCChain] at h
    | .D :: [] => simp [isRatioCChain] at h
    | .D :: .T :: _ => simp [isRatioCChain] at h
    | .D :: .B :: _ => simp [isRatioCChain] at h
    | .D :: .D :: [] => exact Or.inr ⟨0, rfl⟩
    | .D :: .D :: .T :: r => exact Or.inl ⟨1, r, rfl⟩
    | .D :: .D :: k :: r =>
      have hsub : isRatioCChain (k :: r) = true := by
        cases k <;> simp [isRatioCChain] at h ⊢ <;> exact h
      rcases (isRatioCChain_spec (k :: r)).1 hsub with ⟨m, t, hmt⟩ | ⟨m, hm⟩
      · left; refine ⟨m + 1, t, ?_⟩
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 from by omega, List.replicate_succ, List.replicate_succ]
        simp [hmt]
      · right; refine ⟨m + 1, ?_⟩
        rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 from by omega, List.replicate_succ, List.replicate_succ]
        simp [hm]
  · rintro (⟨k, r, rfl⟩ | ⟨k, rfl⟩)
    · induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 from by omega, List.replicate_succ, List.replicate_succ]
        cases k with
        | zero => rfl
        | succ k =>
          change isRatioCChain (List.replicate (2 * (k + 1)) .D ++ .T :: r) = true
          exact ih
    · induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 from by omega, List.replicate_succ, List.replicate_succ]
        change isRatioCChain (List.replicate (2 * (k + 1)) .D) = true
        exact ih
termination_by ch.length

theorem ratioOf_reduce_iff (w : Weight3) (hpos : 0 < w.den) :
    DeterminationMap.Wire.ratioOf (reduce w) = true ↔ 0 < w.wb ∧ w.wa = 2 * w.wb := by
  have hsame := DetMapGeneral.reduce_same w hpos
  have hden_pos : 0 < (reduce w).den := by
    have := DetMapGeneral.gcd4_dvd w
    set g := Nat.gcd (Nat.gcd w.wa w.wb) (Nat.gcd w.wc w.den)
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos this.2.2.2 hpos
    have hg_le : g ≤ w.den := Nat.le_of_dvd hpos this.2.2.2
    simp only [reduce, Nat.ne_of_gt hg_pos, ite_false]
    exact Nat.div_pos hg_le hg_pos
  simp only [DeterminationMap.Wire.ratioOf, decide_eq_true_eq]
  unfold DetMapGeneral.sameWeights at hsame
  constructor
  · rintro ⟨hwb, hwa⟩
    refine ⟨by nlinarith, ?_⟩
    have : w.wa * (reduce w).den = 2 * w.wb * (reduce w).den := by nlinarith
    nlinarith
  · rintro ⟨hwb, hwa⟩
    refine ⟨by nlinarith, ?_⟩
    have : (reduce w).wa * w.den = 2 * (reduce w).wb * w.den := by nlinarith
    nlinarith

theorem evalStep_after_wc0 (r : List DetMapCoupling.Kind) (s : DetMapCoupling.CState)
    (h0 : s.w.wc = 0) : r.foldl DetMapCoupling.evalStep s = s := by
  induction r with
  | nil => rfl
  | cons k t ih =>
    simp only [List.foldl_cons]
    have hstep : DetMapCoupling.evalStep s k = s := by unfold DetMapCoupling.evalStep; simp [h0]
    rw [hstep]; exact ih

/-- Decompose a chain into leading D's plus remainder. -/
def leadD : List DetMapCoupling.Kind → ℕ
  | .D :: r => leadD r + 1
  | _ => 0

theorem chain_split_leadD (ch : List DetMapCoupling.Kind) :
    ∃ r, ch = List.replicate (leadD ch) .D ++ r ∧ (r = [] ∨ ∃ k t, r = k :: t ∧ k ≠ .D) := by
  induction ch with
  | nil => exact ⟨[], rfl, Or.inl rfl⟩
  | cons k t ih =>
    cases k with
    | D =>
      obtain ⟨r, hr, hne⟩ := ih
      exact ⟨r, by simp only [leadD, List.replicate_succ, List.cons_append]; exact congrArg (List.cons .D) hr, hne⟩
    | B => exact ⟨.B :: t, rfl, Or.inr ⟨.B, t, rfl, by decide⟩⟩
    | T => exact ⟨.T :: t, rfl, Or.inr ⟨.T, t, rfl, by decide⟩⟩

/-- Exact characterization of ratioC on any word. -/
theorem ratioC_iff (w : Hist) :
    DetMapCoupling.ratioC w = true ↔ isRatioCChain (normLeadB (DetMapCoupling.chainOfC w)) = true := by
  set ch := normLeadB (DetMapCoupling.chainOfC w) with hch_def
  have hcent : DetMapCoupling.centroidC w = reduce (DetMapCoupling.evalChain ch).w := by
    simp only [DetMapCoupling.centroidC, DetMapCoupling.centroidOfChainC, DetMapCoupling.rawOfC,
      hch_def, evalChain_normLeadB]
  have hpos : 0 < (DetMapCoupling.evalChain ch).w.den := (DetMapCoupling.rawOfC_inv ch).1.2
  rw [DetMapCoupling.ratioC, hcent, ratioOf_reduce_iff _ hpos]
  obtain ⟨r, hr, hne⟩ := chain_split_leadD ch
  have hch_not_B : ∀ t, ch ≠ .B :: t := by
    intro t heq
    rw [hch_def] at heq
    cases hc : DetMapCoupling.chainOfC w with
    | nil => rw [hc] at heq; cases heq
    | cons k s => rw [hc] at heq; cases k <;> cases heq
  rw [isRatioCChain_spec]
  by_cases he : leadD ch % 2 = 0
  · set k := leadD ch / 2
    have hld : leadD ch = 2 * k := by omega
    rw [hld] at hr
    rcases hne with rfl | ⟨x, t, rfl, hxD⟩
    · simp only [List.append_nil] at hr
      rw [hr]
      obtain ⟨_, _, hwa, hz, hposb, _⟩ := evalChain_repD_even k
      constructor
      · intro ⟨hwb, _⟩
        right
        have hkpos : 0 < k := by
          by_contra h0; have : k = 0 := by omega
          have := hz this; omega
        exact ⟨k - 1, by rw [show 2 * (k - 1 + 1) = 2 * k by omega]⟩
      · rintro (⟨m, r', hm⟩ | ⟨m, hm⟩)
        · exfalso
          have hT : DetMapCoupling.Kind.T ∈ List.replicate (2 * k) .D := by rw [hm]; simp
          simp at hT
        · have hlen := congrArg List.length hm
          simp at hlen
          exact ⟨hposb (by omega), hwa⟩
    · cases x with
      | D => exact absurd rfl hxD
      | T =>
        rw [hr]
        obtain ⟨hp, hwc, hwa, _, _, hden⟩ := evalChain_repD_even k
        have hev : DetMapCoupling.evalChain (List.replicate (2 * k) .D ++ .T :: t) =
            DetMapCoupling.evalStep (DetMapCoupling.evalChain (List.replicate (2 * k) .D)) .T := by
          simp only [DetMapCoupling.evalChain, List.foldl_append, List.foldl_cons]
          apply evalStep_after_wc0
          exact (DetMapCoupling.evalStep_wc_zero _ .T).2 (Or.inr rfl)
        rw [hev]
        simp only [DetMapCoupling.evalStep, hwc, Nat.one_ne_zero, ite_false]
        constructor
        · intro _; exact Or.inl ⟨k, t, rfl⟩
        · intro _; exact ⟨by omega, by omega⟩
      | B =>
        have hkpos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0] at hr
          exact hch_not_B t hr
        rw [hr]
        obtain ⟨hp, hwc, hwa, _, hposb, _⟩ := evalChain_repD_even k
        have hkilled : RatioKilled (DetMapCoupling.evalStep (DetMapCoupling.evalChain (List.replicate (2 * k) .D)) .B) := by
          have hb := hposb hkpos
          have ha_ne : (DetMapCoupling.evalChain (List.replicate (2 * k) .D)).w.wa ≠ 0 := by omega
          simp only [DetMapCoupling.evalStep, hwc, Nat.one_ne_zero, ite_false, ha_ne, hp, Bool.false_eq_true, RatioKilled]
          exact ⟨by omega, by omega⟩
        have hfinal : RatioKilled (DetMapCoupling.evalChain (List.replicate (2 * k) .D ++ .B :: t)) := by
          simp only [DetMapCoupling.evalChain, List.foldl_append, List.foldl_cons]
          exact foldl_evalStep_preserves_ratioKilled t _ hkilled
        have hlt : (DetMapCoupling.evalChain (List.replicate (2 * k) .D ++ .B :: t)).w.wa <
            2 * (DetMapCoupling.evalChain (List.replicate (2 * k) .D ++ .B :: t)).w.wb := by
          have hf2 := hfinal.2
          cases hp' : (DetMapCoupling.evalChain (List.replicate (2 * k) .D ++ .B :: t)).p <;>
            simp [hp'] at hf2 <;> omega
        constructor
        · intro ⟨_, heq⟩; omega
        · rintro (⟨m, r', hm⟩ | ⟨m, hm⟩)
          · have hcmp : ∀ a b : ℕ, List.replicate a DetMapCoupling.Kind.D ++ .B :: t =
                List.replicate b .D ++ .T :: r' → False := by
              intro a b
              induction a generalizing b with
              | zero => cases b <;> simp [List.replicate_succ]
              | succ a iha =>
                cases b with
                | zero => simp [List.replicate_succ]
                | succ b => simp [List.replicate_succ]; exact iha b
            exact absurd hm (hcmp (2 * k) (2 * m))
          · have hB : DetMapCoupling.Kind.B ∈ List.replicate (2 * (m + 1)) .D := by rw [← hm]; simp
            simp at hB
  · set k := leadD ch / 2
    have hld : leadD ch = 2 * k + 1 := by omega
    rw [hld] at hr
    have hnot_rhs : ¬ ((∃ m r', ch = List.replicate (2 * m) .D ++ .T :: r') ∨
        (∃ m, ch = List.replicate (2 * (m + 1)) .D)) := by
      rintro (⟨m, r', hm⟩ | ⟨m, hm⟩)
      · have hlf : leadD (List.replicate (2 * m) .D ++ .T :: r') = 2 * m := by
          induction (2 * m) with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, leadD, ihn]
        rw [hm, hlf] at hld; omega
      · have hlf : leadD (List.replicate (2 * (m + 1)) .D) = 2 * (m + 1) := by
          induction (2 * (m + 1)) with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, leadD, ihn]
        rw [hm, hlf] at hld; omega
    simp only [hnot_rhs, iff_false]
    rw [hr]
    obtain ⟨hp, hwc, hwa, hapos, _⟩ := evalChain_repD_odd k
    rcases hne with rfl | ⟨x, t, rfl, hxD⟩
    · simp only [List.append_nil]; omega
    · cases x with
      | D => exact absurd rfl hxD
      | T =>
        have hev : DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D ++ .T :: t) =
            DetMapCoupling.evalStep (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D)) .T := by
          simp only [DetMapCoupling.evalChain, List.foldl_append, List.foldl_cons]
          apply evalStep_after_wc0
          exact (DetMapCoupling.evalStep_wc_zero _ .T).2 (Or.inr rfl)
        rw [hev]
        simp only [DetMapCoupling.evalStep, hwc, Nat.one_ne_zero, ite_false]
        omega
      | B =>
        have hkilled : RatioKilled (DetMapCoupling.evalStep (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D)) .B) := by
          have ha_ne : (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D)).w.wa ≠ 0 := by omega
          simp only [DetMapCoupling.evalStep, hwc, Nat.one_ne_zero, ite_false, ha_ne, hp, ite_true, RatioKilled]
          exact ⟨by omega, by omega⟩
        have hfinal : RatioKilled (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D ++ .B :: t)) := by
          simp only [DetMapCoupling.evalChain, List.foldl_append, List.foldl_cons]
          exact foldl_evalStep_preserves_ratioKilled t _ hkilled
        have hlt : (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D ++ .B :: t)).w.wa <
            2 * (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D ++ .B :: t)).w.wb := by
          have hf2 := hfinal.2
          cases hp' : (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D ++ .B :: t)).p <;>
            simp [hp'] at hf2 <;> omega
        omega

/-- Normal form for ratioC: [.T] if ratioC w = true, [] otherwise. -/
def nf_ratioC (w : Hist) : Hist := if DetMapCoupling.ratioC w then [.T] else []

theorem ratioC_nf_val (w : Hist) :
    DetMapCoupling.ratioC (nf_ratioC w) = DetMapCoupling.ratioC w := by
  cases h : DetMapCoupling.ratioC w <;> simp [nf_ratioC, h] <;> decide

theorem ratioC_nf_eq_iff (x y : Hist) :
    nf_ratioC x = nf_ratioC y ↔ DetMapCoupling.ratioC x = DetMapCoupling.ratioC y := by
  constructor
  · intro h; rw [← ratioC_nf_val x, ← ratioC_nf_val y, h]
  · intro h; simp [nf_ratioC, h]

/-- Separating surprise between paper B and Coupling B on ratio:
    [D, B, D] has ratioG = true (B only holds) but ratioC = false (non-leading B kills ratio). -/
theorem ratio_G_vs_C_DBD :
    DetMapGeneral.ratioG [.D, .B, .D] = true ∧ DetMapCoupling.ratioC [.D, .B, .D] = false :=
  ⟨by decide, by decide⟩

/-! ### 5.3 viewsC (Coupling 3-bit views: 7 of 8 triples reachable, vs 6 for viewsG!) -/

/-- Grok Bot's choice: canonical representative for each reachable viewsC triple. -/
def nf_viewsC (w : Hist) : Hist :=
  match DetMapCoupling.viewsC w with
  | (false, false, false) => []
  | (false, false, true)  => [.D]
  | (true,  false, true)  => [.D, .D]
  | (false, true,  false) => [.B, .T]
  | (false, true,  true)  => [.D, .T]
  | (true,  true,  false) => [.T]
  | (true,  true,  true)  => [.D, .R, .T]
  | _                     => []

theorem mem_chainOfC_D_implies_D (w : Hist) (h : DetMapCoupling.Kind.D ∈ DetMapCoupling.chainOfC w) :
    Op.D ∈ w := by
  have gen : ∀ (st : List DetMapCoupling.Kind) (u : Hist),
      DetMapCoupling.Kind.D ∉ st → Op.D ∉ u →
      DetMapCoupling.Kind.D ∉ u.foldl DetMapCoupling.stepC st := by
    intro st u hst hu
    induction u generalizing st with
    | nil => exact hst
    | cons o r ih =>
      have ho : o ≠ .D := fun heq => hu (by simp [heq])
      have hr : Op.D ∉ r := fun hm => hu (List.mem_cons_of_mem o hm)
      apply ih _ _ hr
      cases o with
      | D => exact absurd rfl ho
      | B => simp [DetMapCoupling.stepC, DetMapCoupling.stepC?, hst]
      | T => simp [DetMapCoupling.stepC, DetMapCoupling.stepC?, hst]
      | R =>
        cases st with
        | nil => simp [DetMapCoupling.stepC, DetMapCoupling.stepC?]
        | cons _ gs => exact fun hm => hst (List.mem_cons_of_mem _ hm)
  by_contra hnoD
  simp only [DetMapCoupling.chainOfC, List.mem_reverse] at h
  exact gen [] w (by simp) hnoD h

theorem viewsC_no_true_false_false (w : Hist) :
    DetMapCoupling.viewsC w ≠ (true, false, false) := by
  intro h
  simp only [DetMapCoupling.viewsC, Prod.mk.injEq] at h
  obtain ⟨hr, ho, hd⟩ := h
  have hnt : DetMapCoupling.Kind.T ∉ DetMapCoupling.chainOfC w := by
    simp only [DetMapCoupling.hasOwnerC, decide_eq_false_iff_not, ne_eq, not_not,
      DetMapCoupling.ownerC_eq_none_iff] at ho
    exact ho
  have hspec := (isRatioCChain_spec _).1 ((ratioC_iff w).1 hr)
  rcases hspec with ⟨k, r, hm⟩ | ⟨k, hm⟩
  · have hT : DetMapCoupling.Kind.T ∈ normLeadB (DetMapCoupling.chainOfC w) := by rw [hm]; simp
    cases hch : DetMapCoupling.chainOfC w with
    | nil => rw [hch] at hT; cases hT
    | cons x s =>
      rw [hch] at hT hnt
      cases x <;> simp [normLeadB] at hT <;> exact hnt (by simp [hT])
  · cases hch : DetMapCoupling.chainOfC w with
    | nil => rw [hch] at hm; simp [normLeadB] at hm
    | cons x s =>
      rw [hch] at hm
      have hD_in_s : DetMapCoupling.Kind.D ∈ s := by
        have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hlen, List.replicate_succ] at hm
        cases x <;> simp [normLeadB] at hm
        · rw [hm]; simp
        · rw [hm]; simp
      have hD_in_ch : DetMapCoupling.Kind.D ∈ DetMapCoupling.chainOfC w := by
        rw [hch]; exact List.mem_cons_of_mem x hD_in_s
      have hD : Op.D ∈ w := mem_chainOfC_D_implies_D w hD_in_ch
      have hcnt : 0 < w.count .D := List.count_pos_iff.2 hD
      have htrue : DeterminationMap.Wire.hasD w = true := by simp [hasD_eq_decide, hcnt]
      simp only [DeterminationMap.Wire.hasD] at htrue
      rw [hd] at htrue; cases htrue

theorem viewsC_nf_val (w : Hist) :
    DetMapCoupling.viewsC (nf_viewsC w) = DetMapCoupling.viewsC w := by
  cases h : DetMapCoupling.viewsC w with
  | mk r o =>
    cases o with
    | mk o d =>
      cases r <;> cases o <;> cases d
      · simp [nf_viewsC, h]; decide
      · simp [nf_viewsC, h]; decide
      · simp [nf_viewsC, h]; decide
      · simp [nf_viewsC, h]; decide
      · exact absurd h (viewsC_no_true_false_false w)
      · simp [nf_viewsC, h]; decide
      · simp [nf_viewsC, h]; decide
      · simp [nf_viewsC, h]; decide

theorem viewsC_nf_eq_iff (x y : Hist) :
    nf_viewsC x = nf_viewsC y ↔ DetMapCoupling.viewsC x = DetMapCoupling.viewsC y := by
  constructor
  · intro h; rw [← viewsC_nf_val x, ← viewsC_nf_val y, h]
  · intro h; simp [nf_viewsC, h]

/-- Separating surprise: viewsC reaches (false, true, false) via [B, T],
    which is impossible for viewsG. -/
theorem viewsC_reaches_ftf :
    DetMapCoupling.viewsC [.B, .T] = (false, true, false) ∧
    ∀ w, DetMapGeneral.viewsG w ≠ (false, true, false) :=
  ⟨by decide, viewsG_no_false_true_false⟩

/-! ### 5.4 centroidC (Coupling centroid): sound local rules + proved non-local collision families -/

theorem centroidC_not_leftCong : ¬ IsLeftCong DetMapCoupling.centroidC := by
  intro h
  have := h [.R] [] [.D] (by decide)
  revert this; decide

theorem centroidC_not_rightCong : ¬ IsRightCong DetMapCoupling.centroidC := by
  intro h
  have h1 := h [.D, .D, .D, .B, .B] [.D, .D, .B, .B, .B, .B, .D] [.R] (by decide)
  revert h1; decide

/-- Sound local rule: parity-1 D/B commutation (when p = true, wa ≠ 0, wc ≠ 0). -/
theorem evalStep_DB_comm (s : DetMapCoupling.CState)
    (hwc : s.w.wc ≠ 0) (hwa : s.w.wa ≠ 0) (hp : s.p = true) :
    DetMapCoupling.evalStep (DetMapCoupling.evalStep s .D) .B =
      DetMapCoupling.evalStep (DetMapCoupling.evalStep s .B) .D := by
  have h2a : 2 * s.w.wa ≠ 0 := by omega
  have h2c : 2 * s.w.wc ≠ 0 := by omega
  simp only [DetMapCoupling.evalStep, hwc, hwa, hp, h2a, h2c, ite_false, Bool.not_true,
    Bool.false_eq_true, DetMapCoupling.CState.mk.injEq, Weight3.mk.injEq, and_true, true_and]
  omega

theorem centroidC_DDB_eq_DBD (r : Hist) (hr : Op.R ∉ r) :
    DetMapCoupling.centroidC (.D :: .D :: .B :: r) =
      DetMapCoupling.centroidC (.D :: .B :: .D :: r) := by
  have h1 : DetMapCoupling.chainOfC (.D :: .D :: .B :: r) = .D :: .D :: .B :: r.map opToKind := by
    have := chainOfC_noR_append [] (.D :: .D :: .B :: r) (by simp [hr])
    simpa [DetMapCoupling.chainOfC, DetMapCoupling.runC, opToKind] using this
  have h2 : DetMapCoupling.chainOfC (.D :: .B :: .D :: r) = .D :: .B :: .D :: r.map opToKind := by
    have := chainOfC_noR_append [] (.D :: .B :: .D :: r) (by simp [hr])
    simpa [DetMapCoupling.chainOfC, DetMapCoupling.runC, opToKind] using this
  simp only [DetMapCoupling.centroidC, DetMapCoupling.centroidOfChainC, DetMapCoupling.rawOfC,
    DetMapCoupling.evalChain, h1, h2, List.foldl_cons]
  have hstep : DetMapCoupling.evalStep (DetMapCoupling.evalStep ⟨⟨1, 0, 1, 2⟩, true⟩ .D) .B =
      DetMapCoupling.evalStep (DetMapCoupling.evalStep ⟨⟨1, 0, 1, 2⟩, true⟩ .B) .D :=
    evalStep_DB_comm ⟨⟨1, 0, 1, 2⟩, true⟩ (by decide) (by decide) rfl
  change reduce ((r.map opToKind).foldl DetMapCoupling.evalStep
      (DetMapCoupling.evalStep (DetMapCoupling.evalStep ⟨⟨1, 0, 1, 2⟩, true⟩ .D) .B)).w =
    reduce ((r.map opToKind).foldl DetMapCoupling.evalStep
      (DetMapCoupling.evalStep (DetMapCoupling.evalStep ⟨⟨1, 0, 1, 2⟩, true⟩ .B) .D)).w
  rw [hstep]

/-- Sound local rule: R-free truncation after T. -/
theorem centroidC_truncT_noR (u v : Hist) (hv : Op.R ∉ v) :
    DetMapCoupling.centroidC (u ++ [.T] ++ v) = DetMapCoupling.centroidC (u ++ [.T]) := by
  have h1 : DetMapCoupling.chainOfC (u ++ [.T] ++ v) =
      DetMapCoupling.chainOfC u ++ .T :: v.map opToKind := by
    rw [List.append_assoc, List.singleton_append, chainOfC_noR_append u (.T :: v) (by simp [hv])]; rfl
  have h2 : DetMapCoupling.chainOfC (u ++ [.T]) = DetMapCoupling.chainOfC u ++ [.T] := by
    rw [chainOfC_noR_append u [.T] (by simp)]; rfl
  simp only [DetMapCoupling.centroidC, DetMapCoupling.centroidOfChainC, DetMapCoupling.rawOfC,
    DetMapCoupling.evalChain, h1, h2, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [evalStep_after_wc0]
  exact (DetMapCoupling.evalStep_wc_zero
    ((DetMapCoupling.chainOfC u).foldl DetMapCoupling.evalStep ⟨⟨0, 0, 1, 1⟩, false⟩) .T).2 (Or.inr rfl)

/-! #### Proved non-local arithmetic collision families for centroidC -/

/-- Exact evalChain on D^{2k+1}: 3*wa = 4^(k+1) - 1, 3*wb = 2*4^k - 2, wc = 1, den = 2*4^k. -/
theorem evalChain_repD_odd_exact (k : ℕ) :
    let s := DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D)
    s.p = true ∧ s.w.wc = 1 ∧ s.w.den = 2 * 4 ^ k ∧
    3 * s.w.wa + 1 = 4 ^ (k + 1) ∧ 3 * s.w.wb + 2 = 2 * 4 ^ k := by
  induction k with
  | zero => simp [DetMapCoupling.evalChain, DetMapCoupling.evalStep]
  | succ k ih =>
    have e : List.replicate (2 * (k + 1) + 1) DetMapCoupling.Kind.D =
        List.replicate (2 * k + 1) .D ++ [.D, .D] := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by omega, List.replicate_add]; rfl
    simp only [DetMapCoupling.evalChain, e, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases ih with ⟨hp, hwc, hden, hwa, hwb⟩
    simp only [DetMapCoupling.evalChain] at hp hwc hden hwa hwb
    simp only [DetMapCoupling.evalStep, hwc, Nat.one_ne_zero, ite_false, hp, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_true, Nat.pow_succ]
    rw [Nat.pow_succ] at hwa
    exact ⟨trivial, trivial, by omega, by omega, by omega⟩

/-- Exact evalChain on D :: B^m: wa = 1, wb = 2^m - 1, wc = 2^m, den = 2 * 2^m. -/
theorem evalChain_D_repB_exact (m : ℕ) :
    DetMapCoupling.evalChain (.D :: List.replicate m .B) =
      ⟨⟨1, 2 ^ m - 1, 2 ^ m, 2 * 2 ^ m⟩, true⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : DetMapCoupling.Kind.D :: List.replicate (m + 1) .B =
        (.D :: List.replicate m .B) ++ [.B] := by
      rw [List.replicate_add]; rfl
    rw [e]
    simp only [DetMapCoupling.evalChain, List.foldl_append]
    simp only [DetMapCoupling.evalChain] at ih
    rw [ih]
    simp only [List.foldl_cons, List.foldl_nil]
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have h2ne : 2 ^ m ≠ 0 := by omega
    simp only [DetMapCoupling.evalStep, h2ne, Nat.one_ne_zero, ite_false,
      DetMapCoupling.CState.mk.injEq, Weight3.mk.injEq, and_true, Nat.pow_succ]
    exact ⟨trivial, by omega, by omega, by omega⟩

/-- Infinite non-local collision family for centroidC:
    For EVERY k : ℕ, D^{2k+1} B T and D B^{2k+1} T have the EXACT SAME raw (and reduced) centroidC,
    even though #D differs by 2k and #B differs by 2k! -/
theorem centroidC_nonlocal_closed_family (k : ℕ) :
    DetMapCoupling.centroidC (List.replicate (2 * k + 1) .D ++ [.B, .T]) =
      DetMapCoupling.centroidC (.D :: List.replicate (2 * k + 1) .B ++ [.T]) := by
  have hch1 : DetMapCoupling.chainOfC (List.replicate (2 * k + 1) .D ++ [.B, .T]) =
      List.replicate (2 * k + 1) .D ++ [.B, .T] := by
    have := chainOfC_noR_append [] (List.replicate (2 * k + 1) .D ++ [.B, .T]) (by simp)
    simpa [DetMapCoupling.chainOfC, DetMapCoupling.runC, opToKind] using this
  have hch2 : DetMapCoupling.chainOfC (.D :: List.replicate (2 * k + 1) .B ++ [.T]) =
      (.D :: List.replicate (2 * k + 1) .B) ++ [.T] := by
    have := chainOfC_noR_append [] (.D :: List.replicate (2 * k + 1) .B ++ [.T]) (by simp)
    simpa [DetMapCoupling.chainOfC, DetMapCoupling.runC, opToKind] using this
  simp only [DetMapCoupling.centroidC, DetMapCoupling.centroidOfChainC, DetMapCoupling.rawOfC, hch1, hch2]
  apply congrArg reduce
  obtain ⟨hp, hwc, hden, hwa, hwb⟩ := evalChain_repD_odd_exact k
  have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [Nat.pow_succ, Nat.pow_mul]; ring
  have hwa_ne : (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D)).w.wa ≠ 0 := by
    rw [Nat.pow_succ] at hwa; omega
  have hlhs : (DetMapCoupling.evalChain (List.replicate (2 * k + 1) .D ++ [.B, .T])).w =
      ⟨4 ^ (k + 1) + 3, 8 * 4 ^ k - 3, 0, 12 * 4 ^ k⟩ := by
    simp only [DetMapCoupling.evalChain, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [DetMapCoupling.evalChain] at hp hwc hden hwa hwb hwa_ne
    simp only [DetMapCoupling.evalStep, hwc, Nat.one_ne_zero, ite_false, hwa_ne,
      show (2 : ℕ) ≠ 0 by decide, Weight3.mk.injEq, hden, Nat.pow_succ]
    rw [Nat.pow_succ] at hwa
    exact ⟨by omega, by omega, trivial, by omega⟩
  have hrhs : (DetMapCoupling.evalChain ((.D :: List.replicate (2 * k + 1) .B) ++ [.T])).w =
      ⟨4 ^ (k + 1) + 3, 8 * 4 ^ k - 3, 0, 12 * 4 ^ k⟩ := by
    simp only [DetMapCoupling.evalChain, List.foldl_append]
    have hD := evalChain_D_repB_exact (2 * k + 1)
    simp only [DetMapCoupling.evalChain] at hD
    rw [hD, hpow]
    simp only [List.foldl_cons, List.foldl_nil]
    simp only [DetMapCoupling.evalStep, show 2 * 4 ^ k ≠ 0 by omega, ite_false,
      Weight3.mk.injEq, Nat.pow_succ]
    exact ⟨by omega, by omega, trivial, by omega⟩
  rw [hlhs, hrhs]

/-- Open-chain binary-carry collision for centroidC (lengths 5 vs 7, wc > 0). -/
theorem centroidC_open_binary_carry :
    DetMapCoupling.centroidC [.D, .D, .D, .B, .B] =
      DetMapCoupling.centroidC [.D, .D, .B, .B, .B, .B, .D] := by decide

/-- Closed cross-length collision for centroidC (lengths 4 vs 5). -/
theorem centroidC_closed_cross_length :
    DetMapCoupling.centroidC [.D, .B, .B, .T] =
      DetMapCoupling.centroidC [.D, .D, .B, .D, .T] := by decide

end DetMapNormal
