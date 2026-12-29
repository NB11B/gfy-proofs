import Mathlib.Tactic.IntervalCases
import ShortestRouteBlockers

/-!
# Bridge 4: blockers, tolls and weighted forward moves together

Every move must strictly increase positive counts. A move's cost may depend on
the count where the move starts, so it can also depend on the count where it lands.
Costs are arbitrary real numbers: the graph has no cycles.
The dynamic program returns both the minimum cost and an actual cheapest route.
As before, only leaf counts are tracked.
-/

set_option linter.deprecated false

namespace UnifiedRoute

open ShortestRouteBridge ShortestRouteBlockers

structure WMove where
  app : ℕ → ℕ
  cost : ℕ → ℝ

abbrev WMoves := List WMove

def WForward (F : WMoves) : Prop := ∀ m ∈ F, ∀ k, 1 ≤ k → k < m.app k

/-- A valid route from a to b, with its total cost and its sequence of moves. -/
inductive Trace (F : WMoves) (B : Blocks) : ℕ → ℕ → ℝ → WMoves → Prop
  | nil (a : ℕ) : Trace F B a a 0 []
  | cons {a b : ℕ} {c : ℝ} {w : WMoves} (m : WMove) (hm : m ∈ F)
      (hb : B (m.app a) = false) :
      Trace F B (m.app a) b c w → Trace F B a b (m.cost a + c) (m :: w)

theorem Trace.le {F : WMoves} {B : Blocks} (hF : WForward F) {a b : ℕ} {c : ℝ}
    {w : WMoves} (h : Trace F B a b c w) (ha : 1 ≤ a) : a ≤ b := by
  induction h with
  | nil => exact le_refl _
  | cons m hm _ _ ih => have := hF m hm _ ha; have := ih (by omega); omega

theorem Trace.snoc {F : WMoves} {B : Blocks} {a b : ℕ} {c : ℝ} {w : WMoves}
    (h : Trace F B a b c w) {m : WMove} (hm : m ∈ F) (hb : B (m.app b) = false) :
    Trace F B a (m.app b) (c + m.cost b) (w ++ [m]) := by
  induction h with
  | nil =>
    simpa using (Trace.cons (F := F) (B := B) m hm hb (Trace.nil _))
  | cons g hg hc _ ih =>
    simpa [add_assoc] using Trace.cons g hg hc (ih hb)

theorem Trace.unsnoc {F : WMoves} {B : Blocks} {a b : ℕ} {c : ℝ} {w : WMoves}
    (h : Trace F B a b c w) :
    (a = b ∧ c = 0 ∧ w = []) ∨
    ∃ u d v m, m ∈ F ∧ m.app u = b ∧ B b = false ∧
      c = d + m.cost u ∧ w = v ++ [m] ∧ Trace F B a u d v := by
  induction h with
  | nil a => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @cons a b c w m hm hb ht ih =>
    right
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨u, d, v, g, hg, hgb, hbb, rfl, rfl, hu⟩
    · exact ⟨a, 0, [], m, hm, rfl, hb, by simp, rfl, .nil a⟩
    · exact ⟨u, m.cost a + d, m :: v, g, hg, hgb, hbb, by ring, rfl, .cons m hm hb hu⟩

abbrev Candidate := Option (ℝ × WMoves)

/-- The stored candidate is a cheapest valid route, or none when no route exists. -/
def CSpec (P : ℝ → WMoves → Prop) (o : Candidate) : Prop :=
  (∀ c w, o = some (c, w) → P c w ∧ ∀ e v, P e v → c ≤ e) ∧
  (o = none → ∀ e v, ¬ P e v)

theorem CSpec.congr {P Q : ℝ → WMoves → Prop} {o : Candidate}
    (h : CSpec P o) (e : ∀ d w, P d w ↔ Q d w) : CSpec Q o := by
  have : P = Q := funext fun d => funext fun w => propext (e d w)
  exact this ▸ h

theorem cspec_none : CSpec (fun _ _ => False) none :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ h => h⟩

noncomputable def choose : Candidate → Candidate → Candidate
  | none, y => y
  | some x, none => some x
  | some x, some y => if x.1 ≤ y.1 then some x else some y

theorem choose_spec {P Q : ℝ → WMoves → Prop} {x y : Candidate}
    (hx : CSpec P x) (hy : CSpec Q y) :
    CSpec (fun e w => P e w ∨ Q e w) (choose x y) := by
  cases x with
  | none => exact hy.congr fun e w => ⟨Or.inr, fun h => h.resolve_left (hx.2 rfl e w)⟩
  | some a =>
    obtain ⟨ha, hla⟩ := hx.1 a.1 a.2 rfl
    cases y with
    | none => exact hx.congr fun e w => ⟨Or.inl, fun h => h.resolve_right (hy.2 rfl e w)⟩
    | some b =>
      obtain ⟨hb, hlb⟩ := hy.1 b.1 b.2 rfl
      by_cases hab : a.1 ≤ b.1
      · simp only [choose, if_pos hab]
        refine ⟨fun c w hw => ?_, fun h => by simp at h⟩
        simp only [Option.some.injEq] at hw
        subst hw
        refine ⟨Or.inl ha, ?_⟩
        rintro e v (he | he)
        · exact hla e v he
        · exact le_trans hab (hlb e v he)
      · simp only [choose, if_neg hab]
        refine ⟨fun c w hw => ?_, fun h => by simp at h⟩
        simp only [Option.some.injEq] at hw
        subst hw
        refine ⟨Or.inr hb, ?_⟩
        rintro e v (he | he)
        · exact le_trans (le_of_lt (lt_of_not_ge hab)) (hla e v he)
        · exact hlb e v he

def extend (u : ℕ) (m : WMove) : Candidate → Candidate
  | none => none
  | some (c, w) => some (c + m.cost u, w ++ [m])

theorem extend_spec {P : ℝ → WMoves → Prop} {x : Candidate} (hx : CSpec P x)
    (u : ℕ) (m : WMove) :
    CSpec (fun e w => ∃ d v, e = d + m.cost u ∧ w = v ++ [m] ∧ P d v)
      (extend u m x) := by
  cases x with
  | none =>
    exact ⟨fun _ _ h => by simp [extend] at h,
      fun _ _ _ ⟨d, v, _, _, hd⟩ => hx.2 rfl d v hd⟩
  | some a =>
    obtain ⟨ha, hl⟩ := hx.1 a.1 a.2 rfl
    refine ⟨fun c w hw => ?_, fun h => by simp [extend] at h⟩
    simp only [extend, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨⟨a.1, a.2, rfl, rfl, ha⟩, ?_⟩
    rintro e v ⟨d, z, rfl, _, hd⟩
    exact add_le_add (hl d z hd) (le_refl _)

/-- Best last moves from one predecessor, preserving distinct costs of moves
that may land on the same count. -/
noncomputable def fromOne (x : Candidate) (u v : ℕ) : WMoves → Candidate
  | [] => none
  | m :: ms =>
    choose (if m.app u = v then extend u m x else none) (fromOne x u v ms)

theorem fromOne_spec {P : ℝ → WMoves → Prop} {x : Candidate} (hx : CSpec P x)
    (u v : ℕ) : ∀ ms : WMoves,
    CSpec (fun e w => ∃ m ∈ ms, ∃ d z,
      m.app u = v ∧ e = d + m.cost u ∧ w = z ++ [m] ∧ P d z)
      (fromOne x u v ms)
  | [] => cspec_none.congr fun e w => by simp
  | m :: ms => by
    have ih := fromOne_spec hx u v ms
    rw [fromOne]
    by_cases hm : m.app u = v
    · rw [if_pos hm]
      refine (choose_spec (extend_spec hx u m) ih).congr fun e w => ⟨?_, ?_⟩
      · rintro (⟨d, z, he, hw, hp⟩ | ⟨g, hg, rest⟩)
        · exact ⟨m, by simp, d, z, hm, he, hw, hp⟩
        · exact ⟨g, by simp [hg], rest⟩
      · rintro ⟨g, hg, d, z, hgv, he, hw, hp⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact Or.inl ⟨d, z, he, hw, hp⟩
        · exact Or.inr ⟨g, hg, d, z, hgv, he, hw, hp⟩
    · rw [if_neg hm]
      refine (choose_spec cspec_none ih).congr fun e w => ⟨?_, ?_⟩
      · rintro (h | ⟨g, hg, rest⟩)
        · exact h.elim
        · exact ⟨g, by simp [hg], rest⟩
      · rintro ⟨g, hg, d, z, hgv, he, hw, hp⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (hm hgv).elim
        · exact Or.inr ⟨g, hg, d, z, hgv, he, hw, hp⟩

noncomputable def wpull (F : WMoves) (lk : ℕ → Candidate) (v : ℕ) : ℕ → Candidate
  | 0 => none
  | u + 1 => choose (fromOne (lk (u + 1)) (u + 1) v F) (wpull F lk v u)

theorem wpull_spec (F : WMoves) (B : Blocks) (lk : ℕ → Candidate) (v : ℕ) :
    ∀ m, (∀ u, 1 ≤ u → u ≤ m → CSpec (Trace F B 1 u) (lk u)) →
      CSpec (fun e w => ∃ u, 1 ≤ u ∧ u ≤ m ∧ ∃ g ∈ F, ∃ d z,
        g.app u = v ∧ e = d + g.cost u ∧ w = z ++ [g] ∧ Trace F B 1 u d z)
        (wpull F lk v m)
  | 0, _ => cspec_none.congr fun e w =>
      ⟨False.elim, fun ⟨u, h1, h2, _⟩ => by omega⟩
  | m + 1, hl => by
    have ih := wpull_spec F B lk v m (fun u h1 h2 => hl u h1 (by omega))
    rw [wpull]
    refine (choose_spec (fromOne_spec (hl (m + 1) (by omega) le_rfl) (m + 1) v F) ih).congr
      fun e w => ⟨?_, ?_⟩
    · rintro (h | ⟨u, h1, h2, h⟩)
      · exact ⟨m + 1, by omega, le_rfl, h⟩
      · exact ⟨u, h1, by omega, h⟩
    · rintro ⟨u, h1, h2, h⟩
      rcases Nat.eq_or_lt_of_le h2 with rfl | h3
      · exact Or.inl h
      · exact Or.inr ⟨u, h1, by omega, h⟩

def wlook (t : List Candidate) (top u : ℕ) : Candidate := t.getD (top - u) none

noncomputable def wtable (F : WMoves) (B : Blocks) : ℕ → List Candidate
  | 0 => [some (0, [])]
  | k + 1 =>
    let t := wtable F B k
    (if B (k + 2) then none else wpull F (wlook t (k + 1)) (k + 2) (k + 1)) :: t

noncomputable def solve (F : WMoves) (B : Blocks) (n : ℕ) : Candidate :=
  (wtable F B (n - 1)).headD none

theorem wtable_spec {F : WMoves} (hF : WForward F) (B : Blocks) :
    ∀ k u, 1 ≤ u → u ≤ k + 1 →
      CSpec (Trace F B 1 u) (wlook (wtable F B k) (k + 1) u)
  | 0, u, h1, h2 => by
    obtain rfl : u = 1 := by omega
    refine ⟨fun c w hc => ?_, fun h => by simp [wtable, wlook] at h⟩
    simp [wtable, wlook] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨.nil 1, ?_⟩
    intro e v he
    rcases he.unsnoc with ⟨_, rfl, _⟩ | ⟨u, d, v', m, hm, hmu, _, _, _, hu⟩
    · exact le_rfl
    · have := hu.le hF le_rfl
      have := hF m hm u this
      omega
  | k + 1, u, h1, h2 => by
    have ih := wtable_spec hF B k
    rcases Nat.eq_or_lt_of_le h2 with rfl | h3
    · simp only [wlook, Nat.sub_self, wtable, List.getD_cons_zero]
      have back : ∀ e w, Trace F B 1 (k + 1 + 1) e w ↔ B (k + 2) = false ∧
          ∃ u, 1 ≤ u ∧ u ≤ k + 1 ∧ ∃ g ∈ F, ∃ d z,
            g.app u = k + 2 ∧ e = d + g.cost u ∧ w = z ++ [g] ∧ Trace F B 1 u d z := by
        intro e w
        constructor
        · intro hw
          rcases hw.unsnoc with ⟨h, _, _⟩ | ⟨u, d, z, g, hg, hgu, hb, he, hw', hu⟩
          · omega
          · have := hu.le hF le_rfl
            have := hF g hg u this
            exact ⟨hb, u, by omega, by omega, g, hg, d, z, hgu, he, hw', hu⟩
        · rintro ⟨hb, u, _, _, g, hg, d, z, hgu, rfl, rfl, hu⟩
          have := hu.snoc hg (hgu ▸ hb)
          rwa [hgu] at this
      cases hb : B (k + 2)
      · simp only [Bool.false_eq_true, if_false]
        exact (wpull_spec F B _ (k + 2) (k + 1) ih).congr fun e w => by
          rw [back]; simp [hb]
      · simp only [if_true]
        exact cspec_none.congr fun e w => by rw [back]; simp [hb]
    · have e : k + 1 + 1 - u = (k + 1 - u) + 1 := by omega
      simp only [wlook, wtable, e, List.getD_cons_succ]
      exact ih u h1 (by omega)

/-- The returned route is valid and cheapest, and none means unreachable. -/
theorem solve_spec {F : WMoves} (hF : WForward F) (B : Blocks) {n : ℕ} (hn : 1 ≤ n) :
    CSpec (Trace F B 1 n) (solve F B n) := by
  have := wtable_spec hF B (n - 1) n hn (by omega)
  rw [show n - 1 + 1 = n by omega] at this
  unfold solve
  unfold wlook at this
  rw [Nat.sub_self] at this
  revert this
  cases wtable F B (n - 1) <;> exact id

def weightedCosts (F : WMoves) (B : Blocks) (n : ℕ) : Set ℝ :=
  {c | ∃ w, Trace F B 1 n c w}

theorem solve_isLeast {F : WMoves} (hF : WForward F) (B : Blocks) {n : ℕ} {c : ℝ}
    {w : WMoves} (hn : 1 ≤ n) (h : solve F B n = some (c, w)) :
    Trace F B 1 n c w ∧ IsLeast (weightedCosts F B n) c := by
  obtain ⟨ht, hl⟩ := (solve_spec hF B hn).1 c w h
  exact ⟨ht, ⟨w, ht⟩, fun e ⟨v, hv⟩ => hl e v hv⟩

theorem solve_none_iff {F : WMoves} (hF : WForward F) (B : Blocks) {n : ℕ}
    (hn : 1 ≤ n) : solve F B n = none ↔ weightedCosts F B n = ∅ := by
  have hs := solve_spec hF B hn
  constructor
  · intro h
    exact Set.eq_empty_iff_forall_notMem.mpr (fun e ⟨w, hw⟩ => hs.2 h e w hw)
  · intro h
    cases hg : solve F B n with
    | none => rfl
    | some p =>
      have : p.1 ∈ weightedCosts F B n := ⟨p.2, (hs.1 p.1 p.2 hg).1⟩
      rw [h] at this
      exact this.elim


/-! ## Correspondence with the earlier, separate models -/

/-- D and T with an arbitrary cost for entering each count. -/
def dt (eD eT : ℕ → ℝ) : WMoves :=
  [⟨fun k => k + 1, fun k => eD (k + 1)⟩,
   ⟨fun k => k + 2, fun k => eT (k + 2)⟩]

theorem dt_forward (eD eT : ℕ → ℝ) : WForward (dt eD eT) := by
  intro m hm k hk
  simp only [dt, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp

theorem dt_forward_trace (eD eT : ℕ → ℝ) (B : Blocks) :
    ∀ (w : Word) (a : ℕ), Clear B a w →
      ∃ v, Trace (dt eD eT) B a (run a w) (ecost eD eT a w) v := by
  intro w
  induction w with
  | nil =>
    intro a _
    exact ⟨[], by simpa [run, gain, ecost] using (Trace.nil (F := dt eD eT) (B := B) a)⟩
  | cons s w ih =>
    intro a h
    obtain ⟨hs, hw⟩ := h
    obtain ⟨v, hv⟩ := ih (a + s.gain) hw
    cases s with
    | D =>
      have hnew := Trace.cons (⟨fun k => k + 1, fun k => eD (k + 1)⟩ : WMove)
        (F := dt eD eT) (by simp [dt]) hs hv
      have hr : run (a + 1) w = run a (.D :: w) := by simp [run, gain, Split.gain]; omega
      change Trace (dt eD eT) B (a + 1) (run (a + 1) w) (ecost eD eT (a + 1) w) v at hv
      rw [← hr]
      exact ⟨_, hnew⟩
    | T =>
      have hnew := Trace.cons (⟨fun k => k + 2, fun k => eT (k + 2)⟩ : WMove)
        (F := dt eD eT) (by simp [dt]) hs hv
      have hr : run (a + 2) w = run a (.T :: w) := by simp [run, gain, Split.gain]; omega
      rw [← hr]
      exact ⟨_, hnew⟩

theorem dt_trace_backward (eD eT : ℕ → ℝ) (B : Blocks) {a b : ℕ} {c : ℝ}
    {v : WMoves} (h : Trace (dt eD eT) B a b c v) :
    ∃ w : Word, Route B a b w ∧ ecost eD eT a w = c := by
  induction h with
  | nil a => exact ⟨[], ⟨trivial, by simp [run, gain]⟩, rfl⟩
  | @cons a b c v m hm hb ht ih =>
    obtain ⟨w, ⟨hc, hr⟩, he⟩ := ih
    simp only [dt, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · refine ⟨.D :: w, ⟨⟨hb, hc⟩, ?_⟩, ?_⟩
      · rw [run_cons]; exact hr
      · simp [ecost, he]
    · refine ⟨.T :: w, ⟨⟨hb, hc⟩, ?_⟩, ?_⟩
      · rw [run_cons]; exact hr
      · simp [ecost, he]

theorem dt_costs (eD eT : ℕ → ℝ) (B : Blocks) (n : ℕ) :
    weightedCosts (dt eD eT) B n =
      {c | ∃ w : Word, Route B 1 n w ∧ ecost eD eT 1 w = c} := by
  ext c
  constructor
  · rintro ⟨v, hv⟩
    exact dt_trace_backward eD eT B hv
  · rintro ⟨w, ⟨hc, hr⟩, he⟩
    obtain ⟨v, hv⟩ := dt_forward_trace eD eT B w 1 hc
    rw [hr, he] at hv
    exact ⟨v, hv⟩

/-- Combined D/T result: blocked counts, move costs and landing tolls together. -/
theorem dt_optimal (B : Blocks) (cD cT : ℝ) (toll : ℕ → ℝ) {n : ℕ} {c : ℝ}
    {v : WMoves} (hn : 1 ≤ n)
    (h : solve (dt (fun k => cD + toll k) (fun k => cT + toll k)) B n = some (c, v)) :
    IsLeast {e | ∃ w : Word, Route B 1 n w ∧
      ecost (fun k => cD + toll k) (fun k => cT + toll k) 1 w = e} c := by
  rw [← dt_costs]
  exact (solve_isLeast (dt_forward _ _) B hn h).2

/-- D, T and doubling, each with its own cost, plus a toll for landing. -/
def dtxW (cD cT cX : ℝ) (toll : ℕ → ℝ) : WMoves :=
  [⟨fun k => k + 1, fun k => cD + toll (k + 1)⟩,
   ⟨fun k => k + 2, fun k => cT + toll (k + 2)⟩,
   ⟨fun k => 2 * k, fun k => cX + toll (2 * k)⟩]

theorem dtxW_forward (cD cT cX : ℝ) (toll : ℕ → ℝ) :
    WForward (dtxW cD cT cX toll) := by
  intro m hm k hk
  simp only [dtxW, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> dsimp <;> omega

def moveCost (cD cT cX : ℝ) (toll : ℕ → ℝ) : ℕ → Move → ℝ
  | a, .D => cD + toll (a + 1)
  | a, .T => cT + toll (a + 2)
  | a, .X => cX + toll (2 * a)

def wordCost (cD cT cX : ℝ) (toll : ℕ → ℝ) : ℕ → List Move → ℝ
  | _, [] => 0
  | a, m :: w => moveCost cD cT cX toll a m + wordCost cD cT cX toll (m.app a) w

/-- Every landing of a D/T/X word is open. -/
def openWord (B : Blocks) : ℕ → List Move → Prop
  | _, [] => True
  | a, m :: w => B (m.app a) = false ∧ openWord B (m.app a) w

theorem dtx_forward_trace (cD cT cX : ℝ) (toll : ℕ → ℝ) (B : Blocks) :
    ∀ (w : List Move) (a : ℕ), openWord B a w →
      ∃ v, Trace (dtxW cD cT cX toll) B a (exec a w) (wordCost cD cT cX toll a w) v := by
  intro w
  induction w with
  | nil =>
    intro a _
    exact ⟨[], .nil a⟩
  | cons s w ih =>
    intro a h
    obtain ⟨v, hv⟩ := ih (s.app a) h.2
    cases s with
    | D =>
      exact ⟨_, Trace.cons ⟨fun k => k + 1, fun k => cD + toll (k + 1)⟩
        (by simp [dtxW]) h.1 hv⟩
    | T =>
      exact ⟨_, Trace.cons ⟨fun k => k + 2, fun k => cT + toll (k + 2)⟩
        (by simp [dtxW]) h.1 hv⟩
    | X =>
      exact ⟨_, Trace.cons ⟨fun k => 2 * k, fun k => cX + toll (2 * k)⟩
        (by simp [dtxW]) h.1 hv⟩

theorem dtx_trace_backward (cD cT cX : ℝ) (toll : ℕ → ℝ) (B : Blocks)
    {a b : ℕ} {c : ℝ} {v : WMoves} (h : Trace (dtxW cD cT cX toll) B a b c v) :
    ∃ w : List Move, openWord B a w ∧ exec a w = b ∧ wordCost cD cT cX toll a w = c := by
  induction h with
  | nil a => exact ⟨[], trivial, rfl, rfl⟩
  | @cons a b c v m hm hb ht ih =>
    obtain ⟨w, ho, he, hc⟩ := ih
    simp only [dtxW, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨.D :: w, ⟨hb, ho⟩, he, by simp [wordCost, moveCost, Move.app, hc]⟩
    · exact ⟨.T :: w, ⟨hb, ho⟩, he, by simp [wordCost, moveCost, Move.app, hc]⟩
    · exact ⟨.X :: w, ⟨hb, ho⟩, he, by simp [wordCost, moveCost, Move.app, hc]⟩

theorem dtx_costs (cD cT cX : ℝ) (toll : ℕ → ℝ) (B : Blocks) (n : ℕ) :
    weightedCosts (dtxW cD cT cX toll) B n =
      {c | ∃ w : List Move, openWord B 1 w ∧ exec 1 w = n ∧
        wordCost cD cT cX toll 1 w = c} := by
  ext c
  constructor
  · rintro ⟨v, hv⟩
    exact dtx_trace_backward cD cT cX toll B hv
  · rintro ⟨w, ho, he, hc⟩
    obtain ⟨v, hv⟩ := dtx_forward_trace cD cT cX toll B w 1 ho
    rw [he, hc] at hv
    exact ⟨v, hv⟩

/-- Combined D/T/X result: arbitrary real costs, tolls and blockers. -/
theorem dtx_optimal (cD cT cX : ℝ) (toll : ℕ → ℝ) (B : Blocks) {n : ℕ}
    {c : ℝ} {v : WMoves} (hn : 1 ≤ n)
    (h : solve (dtxW cD cT cX toll) B n = some (c, v)) :
    IsLeast {e | ∃ w : List Move, openWord B 1 w ∧ exec 1 w = n ∧
      wordCost cD cT cX toll 1 w = e} c := by
  rw [← dtx_costs]
  exact (solve_isLeast (dtxW_forward _ _ _ _) B hn h).2

theorem dtx_none_iff (cD cT cX : ℝ) (toll : ℕ → ℝ) (B : Blocks) {n : ℕ}
    (hn : 1 ≤ n) :
    solve (dtxW cD cT cX toll) B n = none ↔
      ¬ ∃ w : List Move, openWord B 1 w ∧ exec 1 w = n := by
  rw [solve_none_iff (dtxW_forward _ _ _ _) B hn, dtx_costs]
  constructor
  · rintro h ⟨w, ho, he⟩
    have hm : wordCost cD cT cX toll 1 w ∈
        {e | ∃ w : List Move, openWord B 1 w ∧ exec 1 w = n ∧
          wordCost cD cT cX toll 1 w = e} := ⟨w, ho, he, rfl⟩
    rw [h] at hm
    exact hm
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨w, ho, he, _⟩
    exact h ⟨w, ho, he⟩


/-! ## Certificates and a combined example -/

/-- A lower-bound certificate: if every allowed move preserves the bound,
no valid route can end below it. -/
theorem Trace.certificate {F : WMoves} {B : Blocks} (pot : ℕ → ℝ) (bound : ℕ)
    (hF : WForward F)
    (hedge : ∀ m ∈ F, ∀ a, 1 ≤ a → B (m.app a) = false → m.app a ≤ bound →
      pot (m.app a) ≤ pot a + m.cost a)
    {a b : ℕ} {c : ℝ} {w : WMoves} (h : Trace F B a b c w)
    (ha : 1 ≤ a) (hb : b ≤ bound) : pot b ≤ pot a + c := by
  induction h with
  | nil => simp
  | @cons a b c w m hm hopen ht ih =>
    have hlt := hF m hm a ha
    have hle := ht.le hF (by omega)
    have h1 := hedge m hm a ha hopen (by omega)
    have h2 := ih (by omega) hb
    linarith

def exB : Blocks := fun k => k == 3
noncomputable def exToll : ℕ → ℝ := fun k => if k = 4 then 2 else 0
noncomputable def exF : WMoves := dtxW 2 3 1 exToll

noncomputable def exPot (k : ℕ) : ℝ :=
  match k with
  | 1 => 0
  | 2 => 1
  | 3 => 6
  | 4 => 4
  | 5 => 6
  | 6 => 7
  | _ => 0

/-- Without blockers, TX reaches 6 at cost 4. -/
theorem example_unblocked :
    Trace exF noBlocks 1 6 4
      [⟨fun k => k + 2, fun k => 3 + exToll (k + 2)⟩,
       ⟨fun k => 2 * k, fun k => 1 + exToll (2 * k)⟩] := by
  have h := Trace.cons (F := exF) (B := noBlocks) (a := 1)
    ⟨fun k => k + 2, fun k => 3 + exToll (k + 2)⟩ (by simp [exF, dtxW]) rfl
    (Trace.cons (a := 3) ⟨fun k => 2 * k, fun k => 1 + exToll (2 * k)⟩
      (by simp [exF, dtxW]) rfl (Trace.nil 6))
  norm_num [exToll] at h ⊢
  exact h

/-- With 3 blocked and a toll at 4, XXT reaches 6 at cost 7, and 7 is optimal. -/
theorem example_combined :
    openWord exB 1 [.X, .X, .T] ∧ exec 1 [.X, .X, .T] = 6 ∧
    wordCost 2 3 1 exToll 1 [.X, .X, .T] = 7 ∧
    IsLeast (weightedCosts exF exB 6) 7 := by
  have ho : openWord exB 1 [.X, .X, .T] := by
    norm_num [openWord, exB, Move.app]
  have he : exec 1 [.X, .X, .T] = 6 := rfl
  have hc : wordCost 2 3 1 exToll 1 [.X, .X, .T] = 7 := by
    norm_num [wordCost, moveCost, Move.app, exToll]
  refine ⟨ho, he, hc, ?_, ?_⟩
  · change (7 : ℝ) ∈ weightedCosts (dtxW 2 3 1 exToll) exB 6
    rw [dtx_costs]
    exact ⟨[.X, .X, .T], ho, he, hc⟩
  · rintro c ⟨w, hw⟩
    have hedge : ∀ m ∈ exF, ∀ a, 1 ≤ a → exB (m.app a) = false → m.app a ≤ 6 →
        exPot (m.app a) ≤ exPot a + m.cost a := by
      intro m hm a ha hb hend
      have hlt := dtxW_forward 2 3 1 exToll m hm a ha
      have ha6 : a ≤ 6 := by omega
      simp only [exF, dtxW, List.mem_cons, List.not_mem_nil, or_false] at hm
      interval_cases a <;> rcases hm with rfl | rfl | rfl <;>
        simp_all [exB, exPot, exToll] <;> norm_num at *
    have := hw.certificate exPot 6 (dtxW_forward 2 3 1 exToll) hedge le_rfl le_rfl
    simpa [exPot] using this

end UnifiedRoute

#print axioms UnifiedRoute.Trace.le
#print axioms UnifiedRoute.Trace.snoc
#print axioms UnifiedRoute.Trace.unsnoc
#print axioms UnifiedRoute.CSpec.congr
#print axioms UnifiedRoute.cspec_none
#print axioms UnifiedRoute.choose_spec
#print axioms UnifiedRoute.extend_spec
#print axioms UnifiedRoute.fromOne_spec
#print axioms UnifiedRoute.wpull_spec
#print axioms UnifiedRoute.wtable_spec
#print axioms UnifiedRoute.solve_spec
#print axioms UnifiedRoute.solve_isLeast
#print axioms UnifiedRoute.solve_none_iff
#print axioms UnifiedRoute.dt_forward
#print axioms UnifiedRoute.dt_forward_trace
#print axioms UnifiedRoute.dt_trace_backward
#print axioms UnifiedRoute.dt_costs
#print axioms UnifiedRoute.dt_optimal
#print axioms UnifiedRoute.dtxW_forward
#print axioms UnifiedRoute.dtx_forward_trace
#print axioms UnifiedRoute.dtx_trace_backward
#print axioms UnifiedRoute.dtx_costs
#print axioms UnifiedRoute.dtx_optimal
#print axioms UnifiedRoute.dtx_none_iff
#print axioms UnifiedRoute.Trace.certificate
#print axioms UnifiedRoute.example_unblocked
#print axioms UnifiedRoute.example_combined
