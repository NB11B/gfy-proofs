import DetMapCoupling

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace DetMapProbe

open ReadoutHistoryBridge
open DeterminationMap (Det Same IsJoin both det_of_comp det_refl det_trans not_det_of_pair
  det_both_iff det_restrict Node node Sep cell check_sound)

open DeterminationMap (Det)
open DeterminationMap (Det Same det_of_comp det_refl det_trans not_det_of_pair Node node)

def dropTrailB : List Op → List Op
  | [] => []
  | o :: r => match dropTrailB r with
    | [] => if o = .B then [] else [o]
    | s => o :: s

theorem dropTrailB_cons_nil (o : Op) (r : List Op) (h : dropTrailB r = []) :
    dropTrailB (o :: r) = if o = .B then [] else [o] := by
  simp [dropTrailB, h]

theorem dropTrailB_cons_cons (o : Op) (r : List Op) (h : dropTrailB r ≠ []) :
    dropTrailB (o :: r) = o :: dropTrailB r := by
  simp [dropTrailB]

theorem dropTrailB_eq_nil (w : List Op) : dropTrailB w = [] ↔ ∀ o ∈ w, o = .B := by
  induction w with
  | nil => simp [dropTrailB]
  | cons o r ih =>
    by_cases h : dropTrailB r = []
    · rw [dropTrailB_cons_nil o r h]
      by_cases ho : o = .B
      · subst ho; simpa using ih.1 h
      · simp [ho]
    · rw [dropTrailB_cons_cons o r h]
      simp only [List.cons_ne_nil, false_iff]
      intro hall
      exact h (ih.2 fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem step_B_tern (st : List DetMapGeneral.Fan) :
    (DetMapGeneral.step st .B).map DetMapGeneral.Fan.tern = st.map DetMapGeneral.Fan.tern := by
  cases st with
  | nil => rfl
  | cons f r => rfl

theorem foldl_allB_tern (u : List Op) (hu : ∀ x ∈ u, x = .B) (st : List DetMapGeneral.Fan) :
    (u.foldl DetMapGeneral.step st).map DetMapGeneral.Fan.tern = st.map DetMapGeneral.Fan.tern := by
  induction u generalizing st with
  | nil => rfl
  | cons x t ih =>
    have hx : x = .B := hu x List.mem_cons_self
    subst hx
    simp only [List.foldl_cons]
    rw [ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))]
    exact step_B_tern st

theorem decomp (w : List Op) : ∃ k, w = dropTrailB w ++ List.replicate k .B := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons o r ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases h : dropTrailB r = []
    · have hall := (dropTrailB_eq_nil r).1 h
      rw [dropTrailB_cons_nil o r h]
      by_cases ho : o = .B
      · subst ho
        simp only [ite_true, List.nil_append]
        refine ⟨k + 1, ?_⟩
        rw [List.replicate_succ]
        conv_lhs => rw [hk, h]
        rfl
      · simp only [ho, ite_false, List.cons_append, List.nil_append]
        refine ⟨k, ?_⟩
        conv_lhs => rw [hk, h]
        rfl
    · rw [dropTrailB_cons_cons o r h]
      refine ⟨k, ?_⟩
      simp only [List.cons_append]
      conv_lhs => rw [hk]

theorem run_dropTrailB (w : List Op) :
    (DetMapGeneral.run (dropTrailB w)).map DetMapGeneral.Fan.tern =
      (DetMapGeneral.run w).map DetMapGeneral.Fan.tern := by
  obtain ⟨k, hk⟩ := decomp w
  conv_rhs => rw [hk]
  simp only [DetMapGeneral.run, List.foldl_append]
  exact (foldl_allB_tern _ (fun x hx => List.eq_of_mem_replicate hx) _).symm

theorem chain_dropTrailB (w : List Op) : DetMapGeneral.chainOf (dropTrailB w) = DetMapGeneral.chainOf w := by
  simp only [DetMapGeneral.chainOf, List.map_reverse]
  rw [run_dropTrailB]

theorem centroidG_dropTrailB (w : List Op) : DetMapGeneral.centroidG (dropTrailB w) = DetMapGeneral.centroidG w := by
  simp only [DetMapGeneral.centroidG, chain_dropTrailB]

theorem skeleton_det_centroidG : Det dropTrailB DetMapGeneral.centroidG := by
  intro x y h
  rw [← centroidG_dropTrailB x, ← centroidG_dropTrailB y, h]

/-! ### leading B acts as leading D under Coupling -/

/-- Coupling stacks (innermost first, so the root is last) agree above the root, and the
roots are both halvings (D or B). -/
def RootRel (s1 s2 : List DetMapCoupling.Kind) : Prop :=
  s1 = s2 ∨ ∃ t r1 r2, s1 = t ++ [r1] ∧ s2 = t ++ [r2] ∧
    (r1 = .D ∨ r1 = .B) ∧ (r2 = .D ∨ r2 = .B)

theorem stepC_rootRel (o : Op) (s1 s2 : List DetMapCoupling.Kind) (h : RootRel s1 s2) :
    RootRel (DetMapCoupling.stepC s1 o) (DetMapCoupling.stepC s2 o) := by
  rcases h with rfl | ⟨t, r1, r2, h1, h2, hr1, hr2⟩
  · exact Or.inl rfl
  · subst h1; subst h2
    cases o with
    | D => exact Or.inr ⟨.D :: t, r1, r2, rfl, rfl, hr1, hr2⟩
    | B => exact Or.inr ⟨.B :: t, r1, r2, rfl, rfl, hr1, hr2⟩
    | T => exact Or.inr ⟨.T :: t, r1, r2, rfl, rfl, hr1, hr2⟩
    | R =>
      cases t with
      | nil =>
        left
        simp [DetMapCoupling.stepC, DetMapCoupling.stepC?]
      | cons a t' =>
        refine Or.inr ⟨t', r1, r2, ?_, ?_, hr1, hr2⟩ <;> rfl

theorem runC_rootRel (w : List Op) (s1 s2 : List DetMapCoupling.Kind) (h : RootRel s1 s2) :
    RootRel (w.foldl DetMapCoupling.stepC s1) (w.foldl DetMapCoupling.stepC s2) := by
  induction w generalizing s1 s2 with
  | nil => exact h
  | cons o r ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (stepC_rootRel o s1 s2 h)

/-- Chains from the root down: equal, or equal except that the root is D in one and B in the other. -/ 
def ChainRel (c1 c2 : List DetMapCoupling.Kind) : Prop :=
  c1 = c2 ∨ ∃ t r1 r2, c1 = r1 :: t ∧ c2 = r2 :: t ∧
    (r1 = .D ∨ r1 = .B) ∧ (r2 = .D ∨ r2 = .B)

theorem chainC_leading (s : List Op) :
    ChainRel (DetMapCoupling.chainOfC (.D :: s)) (DetMapCoupling.chainOfC (.B :: s)) := by
  have h := runC_rootRel s [.D] [.B] (Or.inr ⟨[], .D, .B, rfl, rfl, Or.inl rfl, Or.inr rfl⟩)
  simp only [DetMapCoupling.chainOfC, DetMapCoupling.runC, List.foldl_cons, DetMapCoupling.stepC,
    DetMapCoupling.stepC?, Option.getD_some] at *
  rcases h with he | ⟨t, r1, r2, h1, h2, hr1, hr2⟩
  · left; rw [he]
  · refine Or.inr ⟨t.reverse, r1, r2, ?_, ?_, hr1, hr2⟩
    · rw [h1, List.reverse_concat]
    · rw [h2, List.reverse_concat]


open ReadoutHistoryBridge
open DeterminationMap (Det)
open DetMapGeneral (reduce)

theorem eval_root_DB :
    DetMapCoupling.evalStep ⟨⟨0, 0, 1, 1⟩, false⟩ .D = DetMapCoupling.evalStep ⟨⟨0, 0, 1, 1⟩, false⟩ .B := rfl

theorem evalChain_chainRel (c1 c2 : List DetMapCoupling.Kind) (h : ChainRel c1 c2) :
    DetMapCoupling.evalChain c1 = DetMapCoupling.evalChain c2 := by
  rcases h with rfl | ⟨t, r1, r2, h1, h2, hr1, hr2⟩
  · rfl
  · subst h1; subst h2
    have e1 : DetMapCoupling.evalStep ⟨⟨0, 0, 1, 1⟩, false⟩ r1 =
        DetMapCoupling.evalStep ⟨⟨0, 0, 1, 1⟩, false⟩ .D := by
      rcases hr1 with rfl | rfl <;> rfl
    have e2 : DetMapCoupling.evalStep ⟨⟨0, 0, 1, 1⟩, false⟩ r2 =
        DetMapCoupling.evalStep ⟨⟨0, 0, 1, 1⟩, false⟩ .D := by
      rcases hr2 with rfl | rfl <;> rfl
    simp only [DetMapCoupling.evalChain, List.foldl_cons]
    rw [e1, e2]

theorem centroidC_leading_B_eq_D (s : List Op) :
    DetMapCoupling.centroidC (.B :: s) = DetMapCoupling.centroidC (.D :: s) := by
  simp only [DetMapCoupling.centroidC, DetMapCoupling.centroidOfChainC, DetMapCoupling.rawOfC]
  rw [evalChain_chainRel _ _ (chainC_leading s)]


open ReadoutHistoryBridge
open DeterminationMap (Det)

def chainWord (w : List Op) : List Op := (DetMapGeneral.chainOf w).map fun b => if b then .T else .D

theorem chainWord_noB (w : List Op) : .B ∉ chainWord w := by
  simp only [chainWord, List.mem_map, not_exists, not_and]
  intro b _
  cases b <;> decide

theorem foldl_chainWord (ch : List Bool) (st : List DetMapGeneral.Fan) (hst : ∀ f ∈ st, f.held = false) :
    (ch.map fun b => if b then Op.T else Op.D).foldl DetMapGeneral.step st =
      (ch.map fun b => (⟨b, false⟩ : DetMapGeneral.Fan)).reverse ++ st := by
  induction ch generalizing st with
  | nil => simp
  | cons b r ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hs : ∀ f ∈ ((⟨b, false⟩ : DetMapGeneral.Fan) :: st), f.held = false := by
      intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · rfl
      · exact hst f hf
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      show List.foldl _ (DetMapGeneral.step st .D) _ = _
      simp only [DetMapGeneral.step, DetMapGeneral.step?, Option.getD_some]
      rw [ih _ hs]; simp
    · simp only [ite_true]
      show List.foldl _ (DetMapGeneral.step st .T) _ = _
      simp only [DetMapGeneral.step, DetMapGeneral.step?, Option.getD_some]
      rw [ih _ hs]; simp

theorem chainOf_chainWord (w : List Op) : DetMapGeneral.chainOf (chainWord w) = DetMapGeneral.chainOf w := by
  simp only [chainWord, DetMapGeneral.chainOf, DetMapGeneral.run]
  rw [foldl_chainWord _ [] (by simp)]
  simp

theorem centroidG_eq_centroidC_chainWord (w : List Op) :
    DetMapGeneral.centroidG w = DetMapCoupling.centroidC (chainWord w) := by
  rw [(DetMapCoupling.agree_noB (chainWord w) (chainWord_noB w)).1]
  simp only [DetMapGeneral.centroidG, chainOf_chainWord]

theorem no_tau_centroidC_eq_centroidG_comp (τ : List Op → List Op) :
    ¬ ∀ w, DetMapCoupling.centroidC w = DetMapGeneral.centroidG (τ w) := by
  intro h
  exact DetMapGeneral.left_nest_unreachable (τ [.D, .B]) ((h [.D, .B]).symm.trans (by decide +kernel))


open ReadoutHistoryBridge
open DeterminationMap (Det)

def rewriteBD (w : List Op) : List Op := w.map fun o => if o = .B then .D else o

def rewriteTail (w : List Op) : List Op × List Op := (rewriteBD w, w.tail)

theorem rewriteBD_length (w : List Op) : (rewriteBD w).length = w.length := List.length_map _

theorem head_cases (a b : Op) (h : (if a = .B then Op.D else a) = (if b = .B then Op.D else b)) :
    a = b ∨ (a = .D ∧ b = .B) ∨ (a = .B ∧ b = .D) := by
  cases a <;> cases b <;> simp_all

theorem rewriteTail_det_centroidC : Det rewriteTail DetMapCoupling.centroidC := by
  intro x y h
  simp only [rewriteTail, Prod.mk.injEq] at h
  obtain ⟨hr, ht⟩ := h
  cases x with
  | nil =>
    cases y with
    | nil => rfl
    | cons b s =>
      have := congrArg List.length hr
      simp [rewriteBD] at this
  | cons a s =>
    cases y with
    | nil =>
      have := congrArg List.length hr
      simp [rewriteBD] at this
    | cons b t =>
      simp only [List.tail_cons] at ht
      subst ht
      simp only [rewriteBD, List.map_cons, List.cons.injEq] at hr
      rcases head_cases a b hr.1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (centroidC_leading_B_eq_D s).symm
      · exact centroidC_leading_B_eq_D s


/-- Paper stacks (innermost first): equal, or the first is the second with one extra
bottom D fan. -/
def BotRel (a b : List DetMapGeneral.Fan) : Prop :=
  a = b ∨ ∃ h, a = b ++ [⟨false, h⟩]

theorem step_botRel (o : Op) (a b : List DetMapGeneral.Fan) (h : BotRel a b) :
    BotRel (DetMapGeneral.step a o) (DetMapGeneral.step b o) := by
  rcases h with rfl | ⟨hb, rfl⟩
  · exact Or.inl rfl
  · cases o with
    | D => exact Or.inr ⟨hb, rfl⟩
    | T => exact Or.inr ⟨hb, rfl⟩
    | B =>
      cases b with
      | nil =>
        exact Or.inr ⟨true, by cases hb <;> rfl⟩
      | cons f r =>
        right; exact ⟨hb, rfl⟩
    | R =>
      cases b with
      | nil =>
        cases hb
        · left; rfl
        · right; exact ⟨true, rfl⟩
      | cons f r =>
        rcases f with ⟨ft, fh⟩
        cases fh
        · exact Or.inr ⟨hb, rfl⟩
        · exact Or.inr ⟨hb, rfl⟩

theorem botRel_T (a b : List DetMapGeneral.Fan) (h : BotRel a b) :
    true ∈ a.map DetMapGeneral.Fan.tern ↔ true ∈ b.map DetMapGeneral.Fan.tern := by
  rcases h with rfl | ⟨hb, rfl⟩
  · rfl
  · simp

theorem run_botRel (w : List Op) (a b : List DetMapGeneral.Fan) (h : BotRel a b) :
    BotRel (w.foldl DetMapGeneral.step a) (w.foldl DetMapGeneral.step b) := by
  induction w generalizing a b with
  | nil => exact h
  | cons o r ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (step_botRel o a b h)

theorem ownerG_leading (s : List Op) :
    (true ∈ DetMapGeneral.chainOf (.D :: s)) ↔ (true ∈ DetMapGeneral.chainOf (.B :: s)) := by
  have h := run_botRel s [⟨false, false⟩] [] (Or.inr ⟨false, rfl⟩)
  have := botRel_T _ _ h
  simp only [DetMapGeneral.chainOf, DetMapGeneral.run, List.foldl_cons, List.map_reverse,
    List.mem_reverse]
  exact this


/-- Coupling stacks agree up to replacing B by D. -/
def BDRel (a b : List DetMapCoupling.Kind) : Prop :=
  a.map (fun k => if k = .B then DetMapCoupling.Kind.D else k) = b

theorem stepC_BDRel (o : Op) (a b : List DetMapCoupling.Kind) (h : BDRel a b) :
    BDRel (DetMapCoupling.stepC a o) (DetMapCoupling.stepC b (if o = .B then .D else o)) := by
  simp only [BDRel] at h ⊢
  cases o <;> cases a <;> cases b <;> simp_all [DetMapCoupling.stepC, DetMapCoupling.stepC?]

theorem foldlC_rewriteBD (w : List Op) (a b : List DetMapCoupling.Kind) (h : BDRel a b) :
    BDRel (w.foldl DetMapCoupling.stepC a) ((rewriteBD w).foldl DetMapCoupling.stepC b) := by
  induction w generalizing a b with
  | nil => exact h
  | cons o r ih =>
    simp only [rewriteBD, List.map_cons, List.foldl_cons]
    exact ih _ _ (stepC_BDRel o a b h)

theorem runC_rewriteBD (w : List Op) :
    BDRel (DetMapCoupling.runC w) (DetMapCoupling.runC (rewriteBD w)) :=
  foldlC_rewriteBD w [] [] rfl

theorem mem_T_map_BD (l : List DetMapCoupling.Kind) :
    .T ∈ l.map (fun k => if k = .B then DetMapCoupling.Kind.D else k) ↔ .T ∈ l := by
  induction l with
  | nil => simp
  | cons k r ih =>
    cases k <;> simp_all

theorem ownerC_rewriteBD (w : List Op) : DetMapCoupling.ownerC (rewriteBD w) = DetMapCoupling.ownerC w := by
  have h := runC_rewriteBD w
  simp only [BDRel] at h
  simp only [DetMapCoupling.ownerC, DetMapCoupling.ownerOfChainC, DetMapCoupling.chainOfC]
  have hm : .T ∈ (DetMapCoupling.runC w).reverse ↔ .T ∈ (DetMapCoupling.runC (rewriteBD w)).reverse := by
    rw [List.mem_reverse, List.mem_reverse, ← h, mem_T_map_BD]
  have hm' : (DetMapCoupling.runC (rewriteBD w)).reverse.contains .T =
      (DetMapCoupling.runC w).reverse.contains .T := by
    cases h1 : (DetMapCoupling.runC (rewriteBD w)).reverse.contains DetMapCoupling.Kind.T <;>
      cases h2 : (DetMapCoupling.runC w).reverse.contains DetMapCoupling.Kind.T <;> simp_all
  exact congrArg (fun b => if b = true then TernaryOwner.exactThirds 2 1 0 else TernaryOwner.none) hm'

theorem foldlC_replicate_B (k : ℕ) (st : List DetMapCoupling.Kind) :
    (List.replicate k Op.B).foldl DetMapCoupling.stepC st = List.replicate k .B ++ st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hs : DetMapCoupling.stepC st .B = .B :: st := rfl
    rw [hs, ih]
    rw [List.replicate_succ']; simp

theorem mem_T_replicate_B_append (k : ℕ) (st : List DetMapCoupling.Kind) :
    .T ∈ List.replicate k DetMapCoupling.Kind.B ++ st ↔ .T ∈ st := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem ownerC_dropTrailB (w : List Op) : DetMapCoupling.ownerC (dropTrailB w) = DetMapCoupling.ownerC w := by
  obtain ⟨k, hk⟩ := decomp w
  have hr : DetMapCoupling.runC w = List.replicate k .B ++ DetMapCoupling.runC (dropTrailB w) := by
    conv_lhs => rw [hk]
    simp only [DetMapCoupling.runC, List.foldl_append]
    exact foldlC_replicate_B k _
  have hm : .T ∈ (DetMapCoupling.runC w).reverse ↔ .T ∈ (DetMapCoupling.runC (dropTrailB w)).reverse := by
    rw [hr, List.reverse_append, List.mem_append, List.mem_reverse, List.mem_reverse]
    simp [List.mem_replicate]
  simp only [DetMapCoupling.ownerC, DetMapCoupling.ownerOfChainC, DetMapCoupling.chainOfC]
  have hc : (DetMapCoupling.runC (dropTrailB w)).reverse.contains .T =
      (DetMapCoupling.runC w).reverse.contains .T := by
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem]
    exact hm.symm
  exact congrArg (fun b => if b = true then TernaryOwner.exactThirds 2 1 0 else TernaryOwner.none) hc

theorem dropTrailB_head (w : List Op) : (dropTrailB w).head? = w.head? ∨ ((dropTrailB w).head? = none ∧ ∀ o ∈ w, o = .B) := by
  induction w with
  | nil => left; rfl
  | cons o r ih =>
    by_cases h : dropTrailB r = []
    · rw [dropTrailB_cons_nil o r h]
      by_cases ho : o = .B
      · subst ho; right; exact ⟨rfl, by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · rfl
          · exact (dropTrailB_eq_nil r).1 h x hx⟩
      · left; simp [ho]
    · rw [dropTrailB_cons_cons o r h]
      left; rfl

theorem startsD_dropTrailB (w : List Op) :
    DeterminationMap.Wire.startsD (dropTrailB w) = DeterminationMap.Wire.startsD w := by
  simp only [DeterminationMap.Wire.startsD]
  rcases dropTrailB_head w with h | ⟨h, hall⟩
  · rw [h]
  · rw [h]
    cases w with
    | nil => rfl
    | cons o r =>
      have : o = .B := hall o List.mem_cons_self
      subst this; rfl

theorem splits_append_B (w : List Op) (k : ℕ) :
    DeterminationMap.Wire.splits (w ++ List.replicate k .B) = DeterminationMap.Wire.splits w := by
  simp only [DeterminationMap.Wire.splits, DeterminationMap.Wire.splitsOf, List.filter_append]
  have : (List.replicate k Op.B).filter (fun o => decide (o = .D ∨ o = .T)) = [] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.filter_cons_of_neg (by decide)]; exact ih
  rw [this, List.append_nil]

theorem splits_dropTrailB (w : List Op) :
    DeterminationMap.Wire.splits (dropTrailB w) = DeterminationMap.Wire.splits w := by
  obtain ⟨k, hk⟩ := decomp w
  conv_rhs => rw [hk]
  exact (splits_append_B _ _).symm

theorem owner_of_mem (w : List Op) : DetMapGeneral.ownerG w =
    if true ∈ DetMapGeneral.chainOf w then .exactThirds 2 1 0 else .none := by
  simp only [DetMapGeneral.ownerG, DetMapGeneral.ownerOfChain_eq]
  by_cases h : true ∈ DetMapGeneral.chainOf w <;> simp [h]

theorem ownerG_leading_eq (s : List Op) : DetMapGeneral.ownerG (.B :: s) = DetMapGeneral.ownerG (.D :: s) := by
  rw [owner_of_mem, owner_of_mem]
  have := ownerG_leading s
  by_cases h : true ∈ DetMapGeneral.chainOf (.D :: s)
  · rw [ite_eq_left h, ite_eq_left (this.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun c => h (this.2 c))]

theorem count_cons_eq (a : Op) (r : List Op) (b : Op) :
    (a :: r).count b = r.count b + (if a = b then 1 else 0) := by
  rw [List.count_cons]
  cases a <;> cases b <;> simp <;> decide

theorem countVec_b (w : List Op) : (countVec w).b = w.count .B := by
  induction w with
  | nil => rfl
  | cons o r ih =>
    simp only [countVec, Vec4.add]
    rw [ih, count_cons_eq]
    cases o <;> simp [Vec4.basis] <;> omega

theorem countVec_t (w : List Op) : (countVec w).t = w.count .T := by
  induction w with
  | nil => rfl
  | cons o r ih =>
    simp only [countVec, Vec4.add]
    rw [ih, count_cons_eq]
    cases o <;> simp [Vec4.basis] <;> omega

theorem rewrite_count_T (w : List Op) : (w.map fun o => if o = .B then Op.D else o).count .T = w.count .T := by
  induction w with
  | nil => rfl
  | cons o r ih =>
    rw [List.map_cons, count_cons_eq, count_cons_eq, ih]
    cases o <;> simp


/-! ## B-position probes (semantics-independent) -/

def numB (w : List Op) : ℕ := w.count .B

def bPositionsFrom : List Op → ℕ → List ℕ
  | [], _ => []
  | o :: r, i => if o = .B then i :: bPositionsFrom r (i + 1) else bPositionsFrom r (i + 1)

def bPositions (w : List Op) : List ℕ := bPositionsFrom w 0

def firstB (w : List Op) : Option ℕ := (bPositions w).head?

def bContextFrom : List Op → ℕ → Option Op → List (ℕ × Option Op)
  | [], _, _ => []
  | o :: r, i, prev =>
    if o = .B then (i, prev) :: bContextFrom r (i + 1) (some o) else bContextFrom r (i + 1) (some o)

def bContext (w : List Op) : List (ℕ × Option Op) := bContextFrom w 0 none

def skeleton : List Op → List Op := dropTrailB

theorem bPositionsFrom_length (w : List Op) (i : ℕ) : (bPositionsFrom w i).length = w.count .B := by
  induction w generalizing i with
  | nil => rfl
  | cons o r ih =>
    rw [count_cons_eq]
    by_cases h : o = .B
    · simp [bPositionsFrom, h, ih]
    · simp [bPositionsFrom, h, ih]

theorem bPositions_numB (w : List Op) : (bPositions w).length = numB w := bPositionsFrom_length w 0

theorem bContextFrom_fst (w : List Op) (i : ℕ) (p : Option Op) :
    (bContextFrom w i p).map Prod.fst = bPositionsFrom w i := by
  induction w generalizing i p with
  | nil => rfl
  | cons o r ih =>
    by_cases h : o = .B
    · simp [bContextFrom, bPositionsFrom, h, ih]
    · simp [bContextFrom, bPositionsFrom, h, ih]

example : firstB [.D, .B, .T, .B] = some 1 ∧ bPositions [.D, .B, .T, .B] = [1, 3] ∧
    bContext [.D, .B, .T, .B] = [(1, some .D), (3, some .T)] ∧ skeleton [.D, .B, .B] = [.D] ∧
    rewriteTail [.B, .D] = ([.D, .D], [.D]) := by decide +kernel

/-! ## Direct arrows involving the probes -/

theorem countVec_d (w : List Op) : (countVec w).d = w.count .D := by
  induction w with
  | nil => rfl
  | cons o r ih =>
    simp only [countVec, Vec4.add]
    rw [ih, count_cons_eq]
    cases o <;> simp [Vec4.basis] <;> omega

theorem count_D_append_B (w : List Op) (k : ℕ) : (w ++ List.replicate k Op.B).count .D = w.count .D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, List.count_append]
    simp [ih]
    decide

theorem hasD_dropTrailB (w : List Op) :
    DeterminationMap.Wire.hasD (dropTrailB w) = DeterminationMap.Wire.hasD w := by
  obtain ⟨k, hk⟩ := decomp w
  simp only [DeterminationMap.Wire.hasD, ClassicalShadowsBridge.gfyViews]
  conv_rhs => rw [hk]
  rw [countVec_d, countVec_d, count_D_append_B]

theorem skeleton_det_chain : Det skeleton DetMapGeneral.WireG.chain := by
  intro x y h
  simp only [skeleton] at h
  show DetMapGeneral.chainOf x = DetMapGeneral.chainOf y
  rw [← chain_dropTrailB x, ← chain_dropTrailB y, h]

theorem skeleton_det_startsD : Det skeleton DeterminationMap.Wire.startsD := by
  intro x y h
  simp only [skeleton] at h
  rw [← startsD_dropTrailB x, ← startsD_dropTrailB y, h]

theorem skeleton_det_splits : Det skeleton DeterminationMap.Wire.splits := by
  intro x y h
  simp only [skeleton] at h
  rw [← splits_dropTrailB x, ← splits_dropTrailB y, h]

theorem skeleton_det_viewsG : Det skeleton DetMapGeneral.viewsG := by
  intro x y h
  have hc : DetMapGeneral.chainOf x = DetMapGeneral.chainOf y := by
    simp only [skeleton] at h
    rw [← chain_dropTrailB x, ← chain_dropTrailB y, h]
  have hd : DeterminationMap.Wire.hasD x = DeterminationMap.Wire.hasD y := by
    simp only [skeleton] at h
    rw [← hasD_dropTrailB x, ← hasD_dropTrailB y, h]
  simp only [DetMapGeneral.viewsG, DetMapGeneral.ratioG, DetMapGeneral.hasOwnerG, DetMapGeneral.centroidG,
    DetMapGeneral.ownerG, hc]
  exact congrArg (fun b => (DeterminationMap.Wire.ratioOf (DetMapGeneral.centroidOfChain (DetMapGeneral.chainOf y)),
    decide (DetMapGeneral.ownerOfChain (DetMapGeneral.chainOf y) ≠ TernaryOwner.none), b)) hd

theorem skeleton_det_ownerC : Det skeleton DetMapCoupling.ownerC := by
  intro x y h
  simp only [skeleton] at h
  rw [← ownerC_dropTrailB x, ← ownerC_dropTrailB y, h]

theorem rewriteBD_det_ownerC : Det rewriteBD DetMapCoupling.ownerC := by
  intro x y h
  rw [← ownerC_rewriteBD x, ← ownerC_rewriteBD y, h]

theorem rewriteBD_det_len : Det rewriteBD DeterminationMap.Wire.len := by
  intro x y h
  simp only [DeterminationMap.Wire.len]
  have := congrArg List.length h
  simp only [rewriteBD, List.length_map] at this
  exact_mod_cast this

theorem rewriteBD_det_numT : Det rewriteBD DeterminationMap.Wire.numT := by
  intro x y h
  simp only [DeterminationMap.Wire.numT]
  have := congrArg (List.count Op.T) h
  simp only [rewriteBD] at this
  rw [rewrite_count_T, rewrite_count_T] at this
  have hx := countVec_t x
  have hy := countVec_t y
  omega

theorem rewriteTail_det_rewriteBD : Det rewriteTail rewriteBD := det_of_comp Prod.fst fun _ => rfl

theorem rewriteTail_det_ownerG : Det rewriteTail DetMapGeneral.ownerG := by
  intro x y h
  simp only [rewriteTail, Prod.mk.injEq] at h
  obtain ⟨hr, ht⟩ := h
  cases x with
  | nil =>
    cases y with
    | nil => rfl
    | cons b s =>
      have := congrArg List.length hr
      simp [rewriteBD] at this
  | cons a s =>
    cases y with
    | nil =>
      have := congrArg List.length hr
      simp [rewriteBD] at this
    | cons b t =>
      simp only [List.tail_cons] at ht
      subst ht
      simp only [rewriteBD, List.map_cons, List.cons.injEq] at hr
      rcases head_cases a b hr.1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (ownerG_leading_eq s).symm
      · exact ownerG_leading_eq s

theorem counts_det_numB : Det DeterminationMap.Wire.counts numB := by
  refine det_of_comp (fun v : Vec4 => v.b.toNat) fun w => ?_
  show (countVec w).b.toNat = w.count .B
  rw [countVec_b]
  simp

theorem bPositions_det_numB : Det bPositions numB := det_of_comp List.length bPositions_numB

theorem bPositions_det_firstB : Det bPositions firstB := det_of_comp List.head? fun _ => rfl

theorem bContext_det_bPositions : Det bContext bPositions :=
  det_of_comp (List.map Prod.fst) fun w => bContextFrom_fst w 0 none

theorem history_det_probe {O : Type} (f : List Op → O) : Det DeterminationMap.Wire.history f :=
  fun _ _ h => congrArg f h

namespace WireGP
open DeterminationMap.Wire (history trajectory bits tail endpoint counts len head startsD numD numT hasD splits splitGain)
open DetMapGeneral (centroidG ownerG ratioG viewsG)
open DetMapGeneral.WireG (chain)
open DeterminationMap.Wire (Hist)

def nodes (i : Fin 26) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroidG, node ownerG, node ratioG, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node viewsG, node chain, node numB, node firstB, node bPositions, node bContext, node rewriteBD, node skeleton, node rewriteTail].getD i (node history)

def edges : List (Fin 26 × Fin 26) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8), (17, 14), (0, 22), (0, 24), (0, 25), (5, 19), (21, 19), (21, 20), (22, 21), (23, 6), (23, 13), (25, 23), (24, 18), (24, 11), (24, 15), (25, 8), (24, 17)]

def seps : List (Sep (Hist) 26) := [
  ⟨24, 6, [], [.B]⟩,
  ⟨4, 8, [.T, .R], [.R, .T]⟩,
  ⟨24, 19, [], [.B]⟩,
  ⟨22, 13, [], [.T]⟩,
  ⟨25, 14, [.D], [.B]⟩,
  ⟨4, 11, [.D, .T], [.T, .D]⟩,
  ⟨4, 20, [.D, .B], [.B, .D]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨18, 14, [], [.D, .R]⟩,
  ⟨22, 9, [], [.T]⟩,
  ⟨24, 3, [.D], [.D, .B]⟩,
  ⟨25, 9, [.D, .D], [.B, .D]⟩,
  ⟨3, 13, [], [.T]⟩,
  ⟨15, 9, [.T], [.T, .R]⟩,
  ⟨18, 11, [], [.D, .R]⟩,
  ⟨22, 14, [], [.D]⟩,
  ⟨24, 20, [], [.B]⟩,
  ⟨10, 8, [.D], [.D, .T]⟩,
  ⟨17, 13, [.T], [.T, .T]⟩,
  ⟨25, 19, [.D], [.B]⟩,
  ⟨22, 11, [], [.D]⟩,
  ⟨25, 16, [.D], [.B]⟩,
  ⟨3, 8, [], [.T]⟩,
  ⟨4, 3, [.D, .D, .T], [.D, .T, .D]⟩,
  ⟨4, 15, [.D, .T], [.T, .D]⟩,
  ⟨17, 7, [.D], [.D, .R]⟩,
  ⟨22, 6, [], [.D]⟩,
  ⟨22, 16, [], [.D]⟩,
  ⟨24, 10, [], [.B]⟩,
  ⟨25, 11, [.D], [.B]⟩,
  ⟨3, 19, [], [.B]⟩,
  ⟨4, 23, [.D, .T], [.T, .D]⟩,
  ⟨10, 13, [.D], [.D, .T]⟩,
  ⟨10, 19, [.D], [.D, .B]⟩,
  ⟨17, 16, [.T], [.T, .T]⟩,
  ⟨20, 19, [.B], [.B, .B]⟩,
  ⟨22, 3, [], [.D, .D]⟩,
  ⟨22, 8, [], [.T]⟩,
  ⟨3, 11, [], [.D]⟩,
  ⟨3, 14, [], [.D]⟩,
  ⟨4, 9, [.D, .T], [.T, .D]⟩,
  ⟨10, 9, [.D], [.D, .D]⟩,
  ⟨10, 16, [.D], [.D, .D]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 12, [.D], [.D, .D, .D]⟩,
  ⟨18, 13, [], [.T, .R]⟩,
  ⟨18, 16, [], [.D, .R]⟩,
  ⟨23, 8, [.T, .D, .R, .R], [.T, .B, .R, .R]⟩,
  ⟨25, 3, [.D, .D], [.B, .D]⟩,
  ⟨25, 20, [.D], [.B]⟩,
  ⟨3, 6, [], [.D]⟩,
  ⟨3, 9, [], [.T]⟩,
  ⟨3, 16, [], [.D]⟩,
  ⟨3, 20, [], [.B]⟩,
  ⟨6, 13, [.D], [.T]⟩,
  ⟨7, 18, [.T], [.T, .D]⟩,
  ⟨9, 8, [.T], [.D, .D]⟩,
  ⟨10, 3, [.D], [.D, .D]⟩,
  ⟨10, 6, [.D], [.D, .D]⟩,
  ⟨10, 20, [.D], [.D, .B]⟩,
  ⟨12, 13, [], [.T]⟩,
  ⟨12, 16, [], [.T]⟩,
  ⟨15, 8, [.T], [.T, .R]⟩,
  ⟨15, 11, [.D], [.B, .D]⟩,
  ⟨16, 13, [.T], [.D, .D]⟩,
  ⟨17, 11, [.D], [.B, .D]⟩,
  ⟨21, 22, [.D, .B], [.T, .B]⟩
]

def table : List (List Bool) := [
[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true]
]

def hops : List (List (Fin 26)) := [
[0, 1, 2, 1, 1, 1, 25, 18, 17, 17, 10, 10, 15, 15, 17, 15, 15, 17, 18, 22, 22, 22, 22, 25, 24, 25],
  [0, 0, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 0, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0, 19, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 21, 21, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 18, 17, 17, 0, 11, 15, 15, 17, 15, 15, 17, 18, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 23, 0, 8, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0]
]

def dists : List (List ℕ) := [
[0, 1, 1, 2, 2, 3, 3, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1, 3, 3, 2, 1, 2, 1, 1],
  [1, 0, 2, 1, 1, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2, 3, 4, 3, 2, 3, 2, 2],
  [1, 2, 0, 3, 3, 4, 4, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2, 4, 4, 3, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 2, 3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 1, 2, 2, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
]

def wits : List (List ℕ) := [
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [12, 12, 12, 0, 12, 12, 50, 22, 22, 51, 38, 38, 39, 12, 39, 12, 52, 22, 22, 30, 53, 30, 30, 12, 12, 12],
  [1, 1, 1, 23, 0, 0, 0, 1, 1, 40, 5, 5, 0, 0, 0, 24, 0, 1, 1, 0, 6, 6, 6, 31, 1, 1],
  [1, 1, 1, 23, 0, 0, 0, 1, 1, 40, 5, 5, 0, 0, 0, 24, 0, 1, 1, 0, 6, 6, 6, 31, 1, 1],
  [1, 1, 1, 23, 4, 4, 0, 1, 1, 11, 5, 5, 4, 54, 4, 4, 21, 1, 1, 19, 6, 6, 6, 31, 1, 1],
  [0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 14, 14, 8, 45, 8, 8, 46, 8, 55, 2, 16, 2, 2, 0, 8, 0],
  [0, 0, 0, 10, 0, 0, 0, 11, 0, 11, 14, 14, 4, 18, 4, 4, 21, 4, 11, 2, 16, 2, 2, 0, 4, 0],
  [0, 0, 0, 10, 0, 0, 0, 25, 56, 0, 14, 14, 8, 18, 8, 8, 34, 8, 25, 2, 16, 2, 2, 0, 8, 0],
  [7, 7, 7, 57, 7, 7, 58, 17, 17, 41, 0, 0, 7, 32, 7, 7, 42, 7, 17, 33, 59, 33, 33, 32, 7, 17],
  [0, 0, 0, 10, 0, 0, 0, 17, 17, 41, 28, 0, 7, 32, 7, 7, 42, 7, 17, 2, 16, 2, 2, 0, 7, 0],
  [0, 0, 0, 10, 0, 0, 0, 1, 1, 13, 5, 5, 0, 60, 0, 24, 61, 1, 1, 2, 6, 2, 2, 0, 1, 0],
  [0, 0, 0, 10, 0, 0, 0, 1, 1, 11, 5, 5, 4, 0, 4, 4, 21, 1, 1, 2, 6, 2, 2, 0, 1, 0],
  [0, 0, 0, 10, 0, 0, 0, 1, 1, 13, 5, 5, 44, 18, 0, 18, 34, 1, 1, 2, 6, 2, 2, 0, 1, 0],
  [0, 0, 0, 10, 0, 0, 0, 13, 62, 13, 28, 63, 0, 0, 0, 0, 0, 13, 13, 2, 16, 2, 2, 0, 13, 0],
  [0, 0, 0, 10, 0, 0, 0, 1, 1, 13, 5, 5, 43, 64, 43, 24, 0, 1, 1, 2, 6, 2, 2, 0, 1, 0],
  [0, 0, 0, 10, 0, 0, 0, 25, 0, 0, 28, 65, 44, 18, 0, 18, 34, 0, 25, 2, 16, 2, 2, 0, 18, 0],
  [0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 14, 14, 8, 45, 8, 8, 46, 8, 0, 2, 16, 2, 2, 0, 8, 0],
  [1, 1, 1, 23, 3, 3, 26, 1, 1, 9, 5, 5, 15, 3, 15, 3, 27, 1, 1, 0, 6, 6, 6, 3, 1, 1],
  [3, 3, 3, 36, 3, 3, 26, 9, 37, 9, 20, 20, 15, 3, 15, 3, 27, 9, 9, 35, 0, 35, 35, 3, 3, 3],
  [3, 3, 3, 36, 3, 3, 26, 9, 37, 9, 20, 20, 15, 3, 15, 3, 27, 9, 9, 0, 0, 0, 66, 3, 3, 3],
  [3, 3, 3, 36, 3, 3, 26, 9, 37, 9, 20, 20, 15, 3, 15, 3, 27, 9, 9, 0, 0, 0, 0, 3, 3, 3],
  [4, 4, 4, 48, 4, 4, 0, 11, 47, 11, 29, 29, 4, 0, 4, 4, 21, 4, 11, 19, 49, 19, 19, 0, 4, 47],
  [0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16, 2, 2, 0, 0, 0],
  [4, 4, 4, 48, 4, 4, 0, 11, 0, 11, 29, 29, 4, 0, 4, 4, 21, 4, 11, 19, 49, 19, 19, 0, 4, 0]
]

def matrix (i j : Fin 26) : Bool := cell table false i j
end WireGP

namespace WireCP
open DeterminationMap.Wire (history trajectory bits tail endpoint counts len head startsD numD numT hasD splits splitGain)
open DetMapCoupling (centroidC ownerC ratioC viewsC)
open DetMapCoupling.WireC (chainC)
open DeterminationMap.Wire (Hist)

def nodes (i : Fin 26) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroidC, node ownerC, node ratioC, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node viewsC, node chainC, node numB, node firstB, node bPositions, node bContext, node rewriteBD, node skeleton, node rewriteTail].getD i (node history)

def edges : List (Fin 26 × Fin 26) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8), (17, 14), (0, 22), (0, 24), (0, 25), (5, 19), (21, 19), (21, 20), (22, 21), (23, 6), (23, 13), (25, 23), (23, 8), (24, 8), (25, 7), (24, 11), (24, 15)]

def seps : List (Sep (Hist) 26) := [
  ⟨4, 8, [.T, .R], [.R, .T]⟩,
  ⟨25, 14, [.D], [.B]⟩,
  ⟨24, 19, [], [.B]⟩,
  ⟨22, 14, [], [.D]⟩,
  ⟨24, 9, [.D, .D], [.D, .D, .B]⟩,
  ⟨18, 13, [], [.T, .R]⟩,
  ⟨25, 20, [.D], [.B]⟩,
  ⟨4, 11, [.D, .T], [.T, .D]⟩,
  ⟨22, 8, [], [.T]⟩,
  ⟨10, 13, [.D], [.D, .T]⟩,
  ⟨4, 20, [.D, .B], [.B, .D]⟩,
  ⟨17, 13, [.T], [.T, .T]⟩,
  ⟨3, 8, [], [.T]⟩,
  ⟨24, 6, [], [.B]⟩,
  ⟨25, 11, [.D], [.B]⟩,
  ⟨4, 3, [.D, .D, .T], [.D, .T, .D]⟩,
  ⟨25, 16, [.D], [.B]⟩,
  ⟨22, 11, [], [.D]⟩,
  ⟨3, 14, [], [.D]⟩,
  ⟨10, 8, [.D], [.D, .T]⟩,
  ⟨18, 19, [], [.B, .R]⟩,
  ⟨23, 9, [.D, .D], [.D, .B]⟩,
  ⟨25, 3, [.D, .D], [.B, .D]⟩,
  ⟨4, 15, [.D, .T], [.T, .D]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨10, 20, [.D], [.D, .B]⟩,
  ⟨17, 7, [], [.B]⟩,
  ⟨22, 6, [], [.D]⟩,
  ⟨22, 9, [], [.T]⟩,
  ⟨22, 13, [], [.T]⟩,
  ⟨22, 16, [], [.D]⟩,
  ⟨3, 19, [], [.B]⟩,
  ⟨15, 11, [.D], [.B, .D]⟩,
  ⟨17, 19, [], [.B]⟩,
  ⟨18, 6, [], [.R]⟩,
  ⟨18, 14, [], [.D, .R]⟩,
  ⟨20, 19, [.B], [.B, .B]⟩,
  ⟨22, 3, [], [.D, .D]⟩,
  ⟨24, 3, [.D], [.D, .B]⟩,
  ⟨25, 19, [.D], [.B]⟩,
  ⟨3, 11, [], [.D]⟩,
  ⟨4, 9, [.D, .T], [.T, .D]⟩,
  ⟨10, 16, [.D], [.D, .D]⟩,
  ⟨12, 16, [], [.T]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 11, [.D, .D], [.B, .D]⟩,
  ⟨17, 12, [.D, .D], [.B, .D]⟩,
  ⟨18, 11, [], [.D, .R]⟩,
  ⟨24, 10, [], [.B]⟩,
  ⟨24, 20, [], [.B]⟩,
  ⟨25, 18, [.D], [.B]⟩,
  ⟨3, 6, [], [.D]⟩,
  ⟨3, 9, [], [.T]⟩,
  ⟨3, 13, [], [.T]⟩,
  ⟨3, 16, [], [.D]⟩,
  ⟨3, 20, [], [.B]⟩,
  ⟨6, 13, [.D], [.T]⟩,
  ⟨9, 8, [.T], [.D, .D]⟩,
  ⟨10, 3, [.D], [.D, .D]⟩,
  ⟨10, 6, [.D], [.D, .D]⟩,
  ⟨10, 9, [.D], [.D, .D]⟩,
  ⟨10, 19, [.D], [.D, .B]⟩,
  ⟨12, 13, [], [.T]⟩,
  ⟨15, 8, [.T], [.T, .R]⟩,
  ⟨16, 13, [.T], [.D, .D]⟩,
  ⟨17, 3, [.D], [.D, .B]⟩,
  ⟨17, 6, [], [.B]⟩,
  ⟨17, 16, [.T], [.T, .T]⟩,
  ⟨17, 20, [], [.B]⟩,
  ⟨18, 3, [], [.D, .R]⟩,
  ⟨18, 16, [], [.D, .R]⟩,
  ⟨18, 20, [], [.B, .R]⟩,
  ⟨21, 22, [.D, .B], [.T, .B]⟩
]

def table : List (List Bool) := [
[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, true, true, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true]
]

def hops : List (List (Fin 26)) := [
[0, 1, 2, 1, 1, 1, 25, 18, 17, 17, 10, 10, 15, 15, 17, 15, 15, 17, 18, 22, 22, 22, 22, 25, 24, 25],
  [0, 0, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 5, 5, 0, 5, 0, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0, 19, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 12, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 21, 21, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 6, 0, 8, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 11, 15, 15, 15, 15, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 23, 7, 23, 7, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0]
]

def dists : List (List ℕ) := [
[0, 1, 1, 2, 2, 3, 3, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1, 3, 3, 2, 1, 2, 1, 1],
  [1, 0, 2, 1, 1, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2, 3, 4, 3, 2, 3, 2, 2],
  [1, 2, 0, 3, 3, 4, 4, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2, 4, 4, 3, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 2, 3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 2, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
]

def wits : List (List ℕ) := [
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [12, 12, 12, 0, 18, 18, 51, 12, 12, 52, 40, 40, 18, 53, 18, 18, 54, 12, 12, 31, 55, 31, 31, 12, 12, 12],
  [0, 0, 0, 15, 0, 0, 0, 0, 0, 41, 7, 7, 0, 0, 0, 23, 0, 0, 0, 0, 10, 10, 10, 0, 0, 0],
  [0, 0, 0, 15, 0, 0, 0, 0, 0, 41, 7, 7, 0, 0, 0, 23, 0, 0, 0, 0, 10, 10, 10, 0, 0, 0],
  [0, 0, 0, 15, 1, 1, 0, 0, 0, 21, 7, 7, 1, 56, 1, 1, 16, 0, 0, 39, 6, 6, 6, 0, 0, 0],
  [1, 1, 1, 22, 1, 1, 34, 0, 0, 0, 14, 14, 1, 5, 1, 1, 16, 1, 50, 20, 6, 6, 6, 5, 1, 5],
  [1, 1, 1, 22, 1, 1, 13, 4, 0, 4, 14, 14, 1, 5, 1, 1, 16, 1, 4, 2, 6, 2, 2, 5, 1, 4],
  [1, 1, 1, 22, 1, 1, 34, 26, 57, 0, 14, 14, 1, 5, 1, 1, 16, 1, 26, 20, 6, 6, 6, 5, 1, 5],
  [9, 9, 9, 58, 9, 9, 59, 19, 19, 60, 0, 0, 24, 9, 24, 9, 42, 19, 19, 61, 25, 25, 25, 9, 9, 9],
  [2, 2, 2, 38, 2, 2, 13, 4, 19, 4, 48, 0, 24, 9, 24, 9, 42, 4, 4, 2, 25, 2, 2, 9, 9, 4],
  [0, 0, 0, 15, 2, 2, 13, 0, 0, 4, 7, 7, 0, 62, 0, 23, 43, 0, 0, 2, 10, 2, 2, 0, 0, 0],
  [0, 0, 0, 15, 1, 1, 13, 0, 0, 4, 7, 7, 1, 0, 1, 1, 16, 0, 0, 2, 6, 2, 2, 0, 0, 0],
  [0, 0, 0, 15, 2, 2, 13, 0, 0, 4, 7, 7, 46, 11, 0, 11, 43, 0, 0, 2, 10, 2, 2, 0, 0, 0],
  [2, 2, 2, 38, 2, 2, 13, 4, 63, 4, 32, 32, 0, 0, 0, 0, 0, 4, 4, 2, 49, 2, 2, 13, 32, 4],
  [0, 0, 0, 15, 2, 2, 13, 0, 0, 4, 7, 7, 44, 64, 44, 23, 0, 0, 0, 2, 10, 2, 2, 0, 0, 0],
  [11, 11, 11, 65, 11, 11, 66, 26, 0, 0, 45, 45, 46, 11, 0, 11, 67, 0, 26, 33, 68, 33, 33, 11, 11, 11],
  [5, 5, 5, 69, 5, 5, 34, 0, 0, 0, 47, 47, 35, 5, 35, 5, 70, 35, 0, 20, 71, 20, 20, 5, 5, 5],
  [0, 0, 0, 15, 3, 3, 27, 0, 0, 28, 7, 7, 3, 29, 3, 3, 30, 0, 0, 0, 10, 10, 10, 0, 0, 0],
  [3, 3, 3, 37, 3, 3, 27, 8, 8, 28, 17, 17, 3, 29, 3, 3, 30, 3, 8, 36, 0, 36, 36, 8, 3, 8],
  [3, 3, 3, 37, 3, 3, 27, 8, 8, 28, 17, 17, 3, 29, 3, 3, 30, 3, 8, 0, 0, 0, 72, 8, 3, 8],
  [3, 3, 3, 37, 3, 3, 27, 8, 8, 28, 17, 17, 3, 29, 3, 3, 30, 3, 8, 0, 0, 0, 0, 8, 3, 8],
  [1, 1, 1, 22, 1, 1, 0, 21, 0, 21, 14, 14, 1, 0, 1, 1, 16, 1, 21, 39, 6, 6, 6, 0, 1, 21],
  [2, 2, 2, 38, 2, 2, 13, 4, 0, 4, 48, 0, 0, 0, 0, 0, 0, 4, 4, 2, 49, 2, 2, 13, 0, 4],
  [1, 1, 1, 22, 1, 1, 0, 0, 0, 0, 14, 14, 1, 0, 1, 1, 16, 1, 50, 39, 6, 6, 6, 0, 1, 0]
]

def matrix (i j : Fin 26) : Bool := cell table false i j
end WireCP

namespace WireGP
open DeterminationMap.Wire (history trajectory bits tail endpoint counts len head startsD numD numT hasD splits splitGain)
open DetMapGeneral (centroidG ownerG ratioG viewsG)
open DetMapGeneral.WireG (chain)

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨DetMapGeneral.WireG.arrow_history_trajectory, DetMapGeneral.WireG.arrow_trajectory_history, DetMapGeneral.WireG.arrow_history_bits, DetMapGeneral.WireG.arrow_bits_history, DetMapGeneral.WireG.arrow_trajectory_tail, DetMapGeneral.WireG.arrow_trajectory_endpoint, DetMapGeneral.WireG.arrow_endpoint_counts, DetMapGeneral.WireG.arrow_counts_endpoint, DetMapGeneral.WireG.arrow_counts_len, DetMapGeneral.WireG.arrow_history_head, DetMapGeneral.WireG.arrow_head_startsD, DetMapGeneral.WireG.arrow_counts_numD, DetMapGeneral.WireG.arrow_counts_numT, DetMapGeneral.WireG.arrow_numD_hasD, DetMapGeneral.WireG.arrow_history_splits, DetMapGeneral.WireG.arrow_splits_numD, DetMapGeneral.WireG.arrow_splits_numT, DetMapGeneral.WireG.arrow_counts_splitGain, DetMapGeneral.WireG.arrow_splits_splitGain, DetMapGeneral.WireG.arrow_history_chain, DetMapGeneral.WireG.arrow_chain_centroidG, DetMapGeneral.WireG.arrow_centroidG_ownerG, DetMapGeneral.WireG.arrow_centroidG_ratioG, DetMapGeneral.WireG.arrow_history_viewsG, DetMapGeneral.WireG.arrow_viewsG_ratioG, DetMapGeneral.WireG.arrow_viewsG_ownerG, DetMapGeneral.WireG.arrow_viewsG_hasD, history_det_probe bContext, history_det_probe skeleton, history_det_probe rewriteTail, counts_det_numB, bPositions_det_numB, bPositions_det_firstB, bContext_det_bPositions, rewriteBD_det_len, rewriteBD_det_numT, rewriteTail_det_rewriteBD, skeleton_det_chain, skeleton_det_startsD, skeleton_det_splits, rewriteTail_det_ownerG, skeleton_det_viewsG⟩

theorem sep_0 : skeleton ([]) = skeleton ([.B]) ∧ len ([]) ≠ len ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_1 : endpoint ([.T, .R]) = endpoint ([.R, .T]) ∧ ownerG ([.T, .R]) ≠ ownerG ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_2 : skeleton ([]) = skeleton ([.B]) ∧ numB ([]) ≠ numB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_3 : bContext ([]) = bContext ([.T]) ∧ numT ([]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_4 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ hasD ([.D]) ≠ hasD ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_5 : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ startsD ([.D, .T]) ≠ startsD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_6 : endpoint ([.D, .B]) = endpoint ([.B, .D]) ∧ firstB ([.D, .B]) ≠ firstB ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_7 : head ([.T]) = head ([.T, .D]) ∧ hasD ([.T]) ≠ hasD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_8 : chain ([]) = chain ([.D, .R]) ∧ hasD ([]) ≠ hasD ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_9 : bContext ([]) = bContext ([.T]) ∧ ratioG ([]) ≠ ratioG ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_10 : skeleton ([.D]) = skeleton ([.D, .B]) ∧ tail ([.D]) ≠ tail ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_11 : rewriteTail ([.D, .D]) = rewriteTail ([.B, .D]) ∧ ratioG ([.D, .D]) ≠ ratioG ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_12 : tail ([]) = tail ([.T]) ∧ numT ([]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_13 : splits ([.T]) = splits ([.T, .R]) ∧ ratioG ([.T]) ≠ ratioG ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_14 : chain ([]) = chain ([.D, .R]) ∧ startsD ([]) ≠ startsD ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_15 : bContext ([]) = bContext ([.D]) ∧ hasD ([]) ≠ hasD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_16 : skeleton ([]) = skeleton ([.B]) ∧ firstB ([]) ≠ firstB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_17 : head ([.D]) = head ([.D, .T]) ∧ ownerG ([.D]) ≠ ownerG ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_18 : viewsG ([.T]) = viewsG ([.T, .T]) ∧ numT ([.T]) ≠ numT ([.T, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_19 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ numB ([.D]) ≠ numB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_20 : bContext ([]) = bContext ([.D]) ∧ startsD ([]) ≠ startsD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_21 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ splitGain ([.D]) ≠ splitGain ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_22 : tail ([]) = tail ([.T]) ∧ ownerG ([]) ≠ ownerG ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_23 : endpoint ([.D, .D, .T]) = endpoint ([.D, .T, .D]) ∧ tail ([.D, .D, .T]) ≠ tail ([.D, .T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_24 : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ splits ([.D, .T]) ≠ splits ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_25 : viewsG ([.D]) = viewsG ([.D, .R]) ∧ centroidG ([.D]) ≠ centroidG ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_26 : bContext ([]) = bContext ([.D]) ∧ len ([]) ≠ len ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_27 : bContext ([]) = bContext ([.D]) ∧ splitGain ([]) ≠ splitGain ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_28 : skeleton ([]) = skeleton ([.B]) ∧ head ([]) ≠ head ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_29 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ startsD ([.D]) ≠ startsD ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_30 : tail ([]) = tail ([.B]) ∧ numB ([]) ≠ numB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_31 : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ rewriteBD ([.D, .T]) ≠ rewriteBD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_32 : head ([.D]) = head ([.D, .T]) ∧ numT ([.D]) ≠ numT ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_33 : head ([.D]) = head ([.D, .B]) ∧ numB ([.D]) ≠ numB ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_34 : viewsG ([.T]) = viewsG ([.T, .T]) ∧ splitGain ([.T]) ≠ splitGain ([.T, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_35 : firstB ([.B]) = firstB ([.B, .B]) ∧ numB ([.B]) ≠ numB ([.B, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_36 : bContext ([]) = bContext ([.D, .D]) ∧ tail ([]) ≠ tail ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_37 : bContext ([]) = bContext ([.T]) ∧ ownerG ([]) ≠ ownerG ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_38 : tail ([]) = tail ([.D]) ∧ startsD ([]) ≠ startsD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_39 : tail ([]) = tail ([.D]) ∧ hasD ([]) ≠ hasD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_40 : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ ratioG ([.D, .T]) ≠ ratioG ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_41 : head ([.D]) = head ([.D, .D]) ∧ ratioG ([.D]) ≠ ratioG ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_42 : head ([.D]) = head ([.D, .D]) ∧ splitGain ([.D]) ≠ splitGain ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_43 : splitGain ([.T]) = splitGain ([.D, .D]) ∧ hasD ([.T]) ≠ hasD ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_44 : viewsG ([.D]) = viewsG ([.D, .D, .D]) ∧ numD ([.D]) ≠ numD ([.D, .D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_45 : chain ([]) = chain ([.T, .R]) ∧ numT ([]) ≠ numT ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_46 : chain ([]) = chain ([.D, .R]) ∧ splitGain ([]) ≠ splitGain ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_47 : rewriteBD ([.T, .D, .R, .R]) = rewriteBD ([.T, .B, .R, .R]) ∧ ownerG ([.T, .D, .R, .R]) ≠ ownerG ([.T, .B, .R, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_48 : rewriteTail ([.D, .D]) = rewriteTail ([.B, .D]) ∧ tail ([.D, .D]) ≠ tail ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_49 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ firstB ([.D]) ≠ firstB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_50 : tail ([]) = tail ([.D]) ∧ len ([]) ≠ len ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_51 : tail ([]) = tail ([.T]) ∧ ratioG ([]) ≠ ratioG ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_52 : tail ([]) = tail ([.D]) ∧ splitGain ([]) ≠ splitGain ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_53 : tail ([]) = tail ([.B]) ∧ firstB ([]) ≠ firstB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_54 : len ([.D]) = len ([.T]) ∧ numT ([.D]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_55 : centroidG ([.T]) = centroidG ([.T, .D]) ∧ chain ([.T]) ≠ chain ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_56 : ratioG ([.T]) = ratioG ([.D, .D]) ∧ ownerG ([.T]) ≠ ownerG ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_57 : head ([.D]) = head ([.D, .D]) ∧ tail ([.D]) ≠ tail ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_58 : head ([.D]) = head ([.D, .D]) ∧ len ([.D]) ≠ len ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_59 : head ([.D]) = head ([.D, .B]) ∧ firstB ([.D]) ≠ firstB ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_60 : numD ([]) = numD ([.T]) ∧ numT ([]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_61 : numD ([]) = numD ([.T]) ∧ splitGain ([]) ≠ splitGain ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_62 : splits ([.T]) = splits ([.T, .R]) ∧ ownerG ([.T]) ≠ ownerG ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_63 : splits ([.D]) = splits ([.B, .D]) ∧ startsD ([.D]) ≠ startsD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_64 : splitGain ([.T]) = splitGain ([.D, .D]) ∧ numT ([.T]) ≠ numT ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_65 : viewsG ([.D]) = viewsG ([.B, .D]) ∧ startsD ([.D]) ≠ startsD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_66 : bPositions ([.D, .B]) = bPositions ([.T, .B]) ∧ bContext ([.D, .B]) ≠ bContext ([.T, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_0, sep_1, sep_2, sep_3, sep_4, sep_5, sep_6, sep_7, sep_8, sep_9, sep_10, sep_11, sep_12, sep_13, sep_14, sep_15, sep_16, sep_17, sep_18, sep_19, sep_20, sep_21, sep_22, sep_23, sep_24, sep_25, sep_26, sep_27, sep_28, sep_29, sep_30, sep_31, sep_32, sep_33, sep_34, sep_35, sep_36, sep_37, sep_38, sep_39, sep_40, sep_41, sep_42, sep_43, sep_44, sep_45, sep_46, sep_47, sep_48, sep_49, sep_50, sep_51, sep_52, sep_53, sep_54, sep_55, sep_56, sep_57, sep_58, sep_59, sep_60, sep_61, sep_62, sep_63, sep_64, sep_65, sep_66⟩

theorem matrix_sound (i j : Fin 26) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok (by decide +kernel) i j

end WireGP

namespace WireCP
open DeterminationMap.Wire (history trajectory bits tail endpoint counts len head startsD numD numT hasD splits splitGain)
open DetMapCoupling (centroidC ownerC ratioC viewsC)
open DetMapCoupling.WireC (chainC)

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨DetMapCoupling.WireC.arrow_history_trajectory, DetMapCoupling.WireC.arrow_trajectory_history, DetMapCoupling.WireC.arrow_history_bits, DetMapCoupling.WireC.arrow_bits_history, DetMapCoupling.WireC.arrow_trajectory_tail, DetMapCoupling.WireC.arrow_trajectory_endpoint, DetMapCoupling.WireC.arrow_endpoint_counts, DetMapCoupling.WireC.arrow_counts_endpoint, DetMapCoupling.WireC.arrow_counts_len, DetMapCoupling.WireC.arrow_history_head, DetMapCoupling.WireC.arrow_head_startsD, DetMapCoupling.WireC.arrow_counts_numD, DetMapCoupling.WireC.arrow_counts_numT, DetMapCoupling.WireC.arrow_numD_hasD, DetMapCoupling.WireC.arrow_history_splits, DetMapCoupling.WireC.arrow_splits_numD, DetMapCoupling.WireC.arrow_splits_numT, DetMapCoupling.WireC.arrow_counts_splitGain, DetMapCoupling.WireC.arrow_splits_splitGain, DetMapCoupling.WireC.arrow_history_chainC, DetMapCoupling.WireC.arrow_chainC_centroidC, DetMapCoupling.WireC.arrow_centroidC_ownerC, DetMapCoupling.WireC.arrow_centroidC_ratioC, DetMapCoupling.WireC.arrow_history_viewsC, DetMapCoupling.WireC.arrow_viewsC_ratioC, DetMapCoupling.WireC.arrow_viewsC_ownerC, DetMapCoupling.WireC.arrow_viewsC_hasD, history_det_probe bContext, history_det_probe skeleton, history_det_probe rewriteTail, counts_det_numB, bPositions_det_numB, bPositions_det_firstB, bContext_det_bPositions, rewriteBD_det_len, rewriteBD_det_numT, rewriteTail_det_rewriteBD, rewriteBD_det_ownerC, skeleton_det_ownerC, rewriteTail_det_centroidC, skeleton_det_startsD, skeleton_det_splits⟩

theorem sep_0 : endpoint ([.T, .R]) = endpoint ([.R, .T]) ∧ ownerC ([.T, .R]) ≠ ownerC ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_1 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ hasD ([.D]) ≠ hasD ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_2 : skeleton ([]) = skeleton ([.B]) ∧ numB ([]) ≠ numB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_3 : bContext ([]) = bContext ([.D]) ∧ hasD ([]) ≠ hasD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_4 : skeleton ([.D, .D]) = skeleton ([.D, .D, .B]) ∧ ratioC ([.D, .D]) ≠ ratioC ([.D, .D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_5 : chainC ([]) = chainC ([.T, .R]) ∧ numT ([]) ≠ numT ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_6 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ firstB ([.D]) ≠ firstB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_7 : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ startsD ([.D, .T]) ≠ startsD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_8 : bContext ([]) = bContext ([.T]) ∧ ownerC ([]) ≠ ownerC ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_9 : head ([.D]) = head ([.D, .T]) ∧ numT ([.D]) ≠ numT ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_10 : endpoint ([.D, .B]) = endpoint ([.B, .D]) ∧ firstB ([.D, .B]) ≠ firstB ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_11 : viewsC ([.T]) = viewsC ([.T, .T]) ∧ numT ([.T]) ≠ numT ([.T, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_12 : tail ([]) = tail ([.T]) ∧ ownerC ([]) ≠ ownerC ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_13 : skeleton ([]) = skeleton ([.B]) ∧ len ([]) ≠ len ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_14 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ startsD ([.D]) ≠ startsD ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_15 : endpoint ([.D, .D, .T]) = endpoint ([.D, .T, .D]) ∧ tail ([.D, .D, .T]) ≠ tail ([.D, .T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_16 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ splitGain ([.D]) ≠ splitGain ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_17 : bContext ([]) = bContext ([.D]) ∧ startsD ([]) ≠ startsD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_18 : tail ([]) = tail ([.D]) ∧ hasD ([]) ≠ hasD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_19 : head ([.D]) = head ([.D, .T]) ∧ ownerC ([.D]) ≠ ownerC ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_20 : chainC ([]) = chainC ([.B, .R]) ∧ numB ([]) ≠ numB ([.B, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_21 : rewriteBD ([.D, .D]) = rewriteBD ([.D, .B]) ∧ ratioC ([.D, .D]) ≠ ratioC ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_22 : rewriteTail ([.D, .D]) = rewriteTail ([.B, .D]) ∧ tail ([.D, .D]) ≠ tail ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_23 : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ splits ([.D, .T]) ≠ splits ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_24 : head ([.T]) = head ([.T, .D]) ∧ hasD ([.T]) ≠ hasD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_25 : head ([.D]) = head ([.D, .B]) ∧ firstB ([.D]) ≠ firstB ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_26 : viewsC ([]) = viewsC ([.B]) ∧ centroidC ([]) ≠ centroidC ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_27 : bContext ([]) = bContext ([.D]) ∧ len ([]) ≠ len ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_28 : bContext ([]) = bContext ([.T]) ∧ ratioC ([]) ≠ ratioC ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_29 : bContext ([]) = bContext ([.T]) ∧ numT ([]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_30 : bContext ([]) = bContext ([.D]) ∧ splitGain ([]) ≠ splitGain ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_31 : tail ([]) = tail ([.B]) ∧ numB ([]) ≠ numB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_32 : splits ([.D]) = splits ([.B, .D]) ∧ startsD ([.D]) ≠ startsD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_33 : viewsC ([]) = viewsC ([.B]) ∧ numB ([]) ≠ numB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_34 : chainC ([]) = chainC ([.R]) ∧ len ([]) ≠ len ([.R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_35 : chainC ([]) = chainC ([.D, .R]) ∧ hasD ([]) ≠ hasD ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_36 : firstB ([.B]) = firstB ([.B, .B]) ∧ numB ([.B]) ≠ numB ([.B, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_37 : bContext ([]) = bContext ([.D, .D]) ∧ tail ([]) ≠ tail ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_38 : skeleton ([.D]) = skeleton ([.D, .B]) ∧ tail ([.D]) ≠ tail ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_39 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ numB ([.D]) ≠ numB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_40 : tail ([]) = tail ([.D]) ∧ startsD ([]) ≠ startsD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_41 : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ ratioC ([.D, .T]) ≠ ratioC ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_42 : head ([.D]) = head ([.D, .D]) ∧ splitGain ([.D]) ≠ splitGain ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_43 : numD ([]) = numD ([.T]) ∧ splitGain ([]) ≠ splitGain ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_44 : splitGain ([.T]) = splitGain ([.D, .D]) ∧ hasD ([.T]) ≠ hasD ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_45 : viewsC ([.D, .D]) = viewsC ([.B, .D]) ∧ startsD ([.D, .D]) ≠ startsD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_46 : viewsC ([.D, .D]) = viewsC ([.B, .D]) ∧ numD ([.D, .D]) ≠ numD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_47 : chainC ([]) = chainC ([.D, .R]) ∧ startsD ([]) ≠ startsD ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_48 : skeleton ([]) = skeleton ([.B]) ∧ head ([]) ≠ head ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_49 : skeleton ([]) = skeleton ([.B]) ∧ firstB ([]) ≠ firstB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_50 : rewriteTail ([.D]) = rewriteTail ([.B]) ∧ chainC ([.D]) ≠ chainC ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_51 : tail ([]) = tail ([.D]) ∧ len ([]) ≠ len ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_52 : tail ([]) = tail ([.T]) ∧ ratioC ([]) ≠ ratioC ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_53 : tail ([]) = tail ([.T]) ∧ numT ([]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_54 : tail ([]) = tail ([.D]) ∧ splitGain ([]) ≠ splitGain ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_55 : tail ([]) = tail ([.B]) ∧ firstB ([]) ≠ firstB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_56 : len ([.D]) = len ([.T]) ∧ numT ([.D]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_57 : ratioC ([.T]) = ratioC ([.D, .D]) ∧ ownerC ([.T]) ≠ ownerC ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_58 : head ([.D]) = head ([.D, .D]) ∧ tail ([.D]) ≠ tail ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_59 : head ([.D]) = head ([.D, .D]) ∧ len ([.D]) ≠ len ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_60 : head ([.D]) = head ([.D, .D]) ∧ ratioC ([.D]) ≠ ratioC ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_61 : head ([.D]) = head ([.D, .B]) ∧ numB ([.D]) ≠ numB ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_62 : numD ([]) = numD ([.T]) ∧ numT ([]) ≠ numT ([.T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_63 : splits ([.T]) = splits ([.T, .R]) ∧ ownerC ([.T]) ≠ ownerC ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_64 : splitGain ([.T]) = splitGain ([.D, .D]) ∧ numT ([.T]) ≠ numT ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_65 : viewsC ([.D]) = viewsC ([.D, .B]) ∧ tail ([.D]) ≠ tail ([.D, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_66 : viewsC ([]) = viewsC ([.B]) ∧ len ([]) ≠ len ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_67 : viewsC ([.T]) = viewsC ([.T, .T]) ∧ splitGain ([.T]) ≠ splitGain ([.T, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_68 : viewsC ([]) = viewsC ([.B]) ∧ firstB ([]) ≠ firstB ([.B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_69 : chainC ([]) = chainC ([.D, .R]) ∧ tail ([]) ≠ tail ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_70 : chainC ([]) = chainC ([.D, .R]) ∧ splitGain ([]) ≠ splitGain ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_71 : chainC ([]) = chainC ([.B, .R]) ∧ firstB ([]) ≠ firstB ([.B, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_72 : bPositions ([.D, .B]) = bPositions ([.T, .B]) ∧ bContext ([.D, .B]) ≠ bContext ([.T, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_0, sep_1, sep_2, sep_3, sep_4, sep_5, sep_6, sep_7, sep_8, sep_9, sep_10, sep_11, sep_12, sep_13, sep_14, sep_15, sep_16, sep_17, sep_18, sep_19, sep_20, sep_21, sep_22, sep_23, sep_24, sep_25, sep_26, sep_27, sep_28, sep_29, sep_30, sep_31, sep_32, sep_33, sep_34, sep_35, sep_36, sep_37, sep_38, sep_39, sep_40, sep_41, sep_42, sep_43, sep_44, sep_45, sep_46, sep_47, sep_48, sep_49, sep_50, sep_51, sep_52, sep_53, sep_54, sep_55, sep_56, sep_57, sep_58, sep_59, sep_60, sep_61, sep_62, sep_63, sep_64, sep_65, sep_66, sep_67, sep_68, sep_69, sep_70, sep_71, sep_72⟩

theorem matrix_sound (i j : Fin 26) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok (by decide +kernel) i j

end WireCP

/-! ## Profiles -/

/-- `X` and `Y` have the same profile relative to the node set `N` when, for every node of `N`,
`X` determines it iff `Y` does, and it determines `X` iff it determines `Y`. -/
def SameProfile {H : Type} {n : ℕ} (N : Fin n → Node H) (X Y : Node H) : Prop :=
  ∀ i, (X.Det (N i) ↔ Y.Det (N i)) ∧ ((N i).Det X ↔ (N i).Det Y)

/-- Same kernel implies same profile, relative to any node set. -/
theorem same_kernel_same_profile {H : Type} {n : ℕ} (N : Fin n → Node H) (X Y : Node H)
    (h : Same X.read Y.read) : SameProfile N X Y := by
  intro i
  exact ⟨⟨fun d => det_trans h.2 d, fun d => det_trans h.1 d⟩,
    ⟨fun d => det_trans d h.1, fun d => det_trans d h.2⟩⟩

/-- Corresponding profiles across the two semantics agree on the nodes with index `< m`:
the profile of `centroidG` in `WireGP` and the profile of `centroidC` in `WireCP`, compared
index by index. Indices 0–6 and 10–16 and 19–25 name literally the same function in both
lists; slots 8, 9, 17, 18 (`owner`, `ratio`, `views`, `chain`) correspond by role. -/
def CorrProfileEqUpTo (m : ℕ) : Prop :=
  ∀ i : Fin 26, i.val < m →
    ((node DetMapGeneral.centroidG).Det (WireGP.nodes i) ↔
      (node DetMapCoupling.centroidC).Det (WireCP.nodes i)) ∧
    ((WireGP.nodes i).Det (node DetMapGeneral.centroidG) ↔
      (WireCP.nodes i).Det (node DetMapCoupling.centroidC))

theorem corr_profile_iff (i : Fin 26) :
    ((node DetMapGeneral.centroidG).Det (WireGP.nodes i) ↔ WireGP.matrix 7 i = true) ∧
    ((node DetMapCoupling.centroidC).Det (WireCP.nodes i) ↔ WireCP.matrix 7 i = true) ∧
    ((WireGP.nodes i).Det (node DetMapGeneral.centroidG) ↔ WireGP.matrix i 7 = true) ∧
    ((WireCP.nodes i).Det (node DetMapCoupling.centroidC) ↔ WireCP.matrix i 7 = true) := by
  have hG : WireGP.nodes 7 = node DetMapGeneral.centroidG := rfl
  have hC : WireCP.nodes 7 = node DetMapCoupling.centroidC := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hG]; exact (WireGP.matrix_sound 7 i).1.symm
  · rw [← hC]; exact (WireCP.matrix_sound 7 i).1.symm
  · rw [← hG]; exact (WireGP.matrix_sound i 7).1.symm
  · rw [← hC]; exact (WireCP.matrix_sound i 7).1.symm

/-- With the five suggested probes (indices 19–23) added, the corresponding profiles still agree. -/
theorem listed_probes_profiles_agree : CorrProfileEqUpTo 24 := by
  intro i hi
  obtain ⟨a, b, c, d⟩ := corr_profile_iff i
  have e : WireGP.matrix 7 i = WireCP.matrix 7 i ∧ WireGP.matrix i 7 = WireCP.matrix i 7 := by
    have hall : ∀ j : Fin 26, j.val < 24 →
        WireGP.matrix 7 j = WireCP.matrix 7 j ∧ WireGP.matrix j 7 = WireCP.matrix j 7 := by
      decide +kernel
    exact hall i hi
  rw [a, b, c, d]
  exact ⟨by rw [e.1], by rw [e.2]⟩

/-- With all seven probes, the corresponding profiles differ, at `skeleton`. -/
theorem skeleton_separates_profiles : ¬ CorrProfileEqUpTo 26 := by
  intro h
  have := (h 24 (by decide)).2
  obtain ⟨_, _, c, d⟩ := corr_profile_iff 24
  rw [c, d] at this
  have h1 : WireGP.matrix 24 7 = true := by decide +kernel
  have h2 : WireCP.matrix 24 7 = false := by decide +kernel
  rw [h1, h2] at this
  exact absurd (this.1 rfl) (by decide)

theorem skeleton_det_centroidG' : Det skeleton DetMapGeneral.centroidG := skeleton_det_centroidG

theorem skeleton_not_det_centroidC : ¬ Det skeleton DetMapCoupling.centroidC :=
  not_det_of_pair [] [.B] (by decide +kernel) (by decide +kernel)

theorem rewriteTail_det_centroidC' : Det rewriteTail DetMapCoupling.centroidC := rewriteTail_det_centroidC

theorem rewriteTail_not_det_centroidG : ¬ Det rewriteTail DetMapGeneral.centroidG :=
  not_det_of_pair [.D] [.B] (by decide +kernel) (by decide +kernel)

/-- `rewriteTail` also separates the profiles, in the other direction. -/
theorem rewriteTail_separates_profiles :
    ¬ ((WireGP.nodes 25).Det (node DetMapGeneral.centroidG) ↔
      (WireCP.nodes 25).Det (node DetMapCoupling.centroidC)) := by
  obtain ⟨_, _, c, d⟩ := corr_profile_iff 25
  rw [c, d]
  have h1 : WireGP.matrix 25 7 = false := by decide +kernel
  have h2 : WireCP.matrix 25 7 = true := by decide +kernel
  rw [h1, h2]
  decide

/-- The two centroids have different kernels: neither determines the other. -/
theorem centroids_different_kernels :
    ¬ Same DetMapGeneral.centroidG DetMapCoupling.centroidC := by
  intro h
  exact DetMapCoupling.WireC.centroidG_not_det_centroidC h.1

/-- Converse of `same_kernel_same_profile` fails: before the probes, the corresponding profiles
agree (take `m = 19`), yet the kernels differ. -/
theorem profile_not_determine_kernel :
    CorrProfileEqUpTo 19 ∧ ¬ Same DetMapGeneral.centroidG DetMapCoupling.centroidC :=
  ⟨fun i hi => listed_probes_profiles_agree i (by omega), centroids_different_kernels⟩

/-! ### Minimality among the suggested probes -/

/-- None of `numB`, `firstB`, `bPositions`, `bContext`, `rewriteBD` determines either centroid. -/
theorem listed_probe_not_det (i : Fin 26) (h1 : 19 ≤ i.val) (h2 : i.val ≤ 23) :
    ¬ (WireGP.nodes i).Det (node DetMapGeneral.centroidG) ∧
    ¬ (WireCP.nodes i).Det (node DetMapCoupling.centroidC) := by
  obtain ⟨_, _, c, d⟩ := corr_profile_iff i
  rw [c, d]
  have e : WireGP.matrix i 7 = false ∧ WireCP.matrix i 7 = false := by
    have hall : ∀ j : Fin 26, 19 ≤ j.val → j.val ≤ 23 →
        WireGP.matrix j 7 = false ∧ WireCP.matrix j 7 = false := by
      decide +kernel
    exact hall i h1 h2
  rw [e.1, e.2]
  decide

/-- Neither centroid determines any of the five suggested probes. -/
theorem centroid_not_det_listed_probe (i : Fin 26) (h1 : 19 ≤ i.val) (h2 : i.val ≤ 23) :
    ¬ (node DetMapGeneral.centroidG).Det (WireGP.nodes i) ∧
    ¬ (node DetMapCoupling.centroidC).Det (WireCP.nodes i) := by
  obtain ⟨a, b, _, _⟩ := corr_profile_iff i
  rw [a, b]
  have e : WireGP.matrix 7 i = false ∧ WireCP.matrix 7 i = false := by
    have hall : ∀ j : Fin 26, 19 ≤ j.val → j.val ≤ 23 →
        WireGP.matrix 7 j = false ∧ WireCP.matrix 7 j = false := by
      decide +kernel
    exact hall i h1 h2
  rw [e.1, e.2]
  decide

/-! ## Cell-by-cell comparison of the extended maps -/

/-- Cells in which `WireGP` and `WireCP` differ. -/
def changedCells : List (Fin 26 × Fin 26) := [(23, 8), (24, 7), (24, 9), (24, 17), (24, 18), (25, 7), (25, 9)]

theorem changed_cells (i j : Fin 26) :
    (i, j) ∈ changedCells ↔ WireGP.matrix i j ≠ WireCP.matrix i j := by
  have h : ∀ i j : Fin 26, ((i, j) ∈ changedCells) = (WireGP.matrix i j ≠ WireCP.matrix i j) := by
    decide +kernel
  rw [h]

/-- The original 19 × 19 block is unchanged. -/
theorem old_block_unchanged (i j : Fin 26) (hi : i.val < 19) (hj : j.val < 19) :
    WireGP.matrix i j = WireCP.matrix i j := by
  have h : ∀ i j : Fin 26, i.val < 19 → j.val < 19 → WireGP.matrix i j = WireCP.matrix i j := by
    decide +kernel
  exact h i j hi hj

theorem totals_G : ((List.finRange 26).map fun i => ((List.finRange 26).filter fun j =>
    i != j && WireGP.matrix i j).length).sum = 125 := by decide +kernel

theorem totals_C : ((List.finRange 26).map fun i => ((List.finRange 26).filter fun j =>
    i != j && WireCP.matrix i j).length).sum = 124 := by decide +kernel

end DetMapProbe
