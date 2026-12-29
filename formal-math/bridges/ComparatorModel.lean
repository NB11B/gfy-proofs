import FanForestKnowsAt

/-!
# The two-rail comparator on the live-graph model

Adds the complementary two-rail comparator of N. J. Bocker, "An Ontology of Math from First
Principles" (rev. 04, §10) to the live graph of FanForestKnowsAt.lean, with knowledge facts
stated through gln's KnowsAt and the certified stopping loop of §09-§10.

## What follows the paper (§10)
- Inputs are nonnegative integers P, Q. Rail A carries (P, Q); rail B carries (Q+1, P).
- Each left token owns a hold on its rail's exit.
- A matched right token owns a hold on its left mate.
- An unmatched left token carries an unowned hold.
- Under any maximal run of token returns, A's exit is enabled iff P ≤ Q and B's iff Q+1 ≤ P.
- The run and the guards use only the Return guard of the live graph.
- Deleting only the comparison bonds opens both exits.
- Certified stopping: for W = a/b and tolerance c/d, load P = a*d, Q = b*c.

## Modeling choices of this file (not stated in the paper)
1. Every token and every exit is a supplied seed opened by one D. A hold "on" a cell touches
   the first child of its fan. Cells are numbered in a fixed order chosen here.
2. The supplied zipper pairs the i-th left token with the i-th right token.
3. Unmatched right tokens get a fan and no bonds, so they return freely.
4. The maximal run may close any enabled token, in any order, but not the exits. The exits
   are probed afterwards; a separate dispatch step closes the enabled exit.
5. "The comparison bonds" are all bonds installed by the loader.
6. Records and their placement in the plane are inherited from FanForestKnowsAt. To compare
   different inputs at the same addresses, §3 uses a fixed-capacity board with the same wiring.
7. Using the comparator on the signed lanes of §02 is an extension of this file.
8. The loop loads reduced fractions and starts at degree 0. The raw packet forms and event
   counts of §09 are not modelled.
9. For §A.3 the stop test is read as min(cap, ⌈w/ε⌉) ≤ 1 with cap ≥ 2.
-/

namespace ComparatorModel

open AbcFoundations AbcFoundations.Tiling AbcFoundations.Tiling.PatternTensors
open FanForestKnowsAt

macro "om" : tactic => `(tactic| ((try dsimp only [Addr] at *); omega))

/-! ## 1. A network of held cells -/

/-- K cells, each a seed opened by D. A hold (o, t) is a bond owned by cell o (or unowned)
on the first child of cell t. Cells listed in exits are not closed during the run. -/
structure Net where
  K : ℕ
  holds : List (Option ℕ × ℕ)
  exits : List ℕ

namespace Net
variable (N : Net)

def pin (t : ℕ) : ℕ := N.K + 2 * t
def coh (t : ℕ) : List Addr := [N.K + 2 * t, N.K + 2 * t + 1]
def bondOf (h : Option ℕ × ℕ) : Bond := ⟨h.1, [N.pin h.2]⟩

/-- Every hold names existing cells and no cell holds itself. -/
def Valid : Prop := ∀ h ∈ N.holds, h.2 < N.K ∧ ∀ o, h.1 = some o → o < N.K ∧ o ≠ h.2

def isOpen (f : Forest) (j : ℕ) : Bool := enabled f j (N.coh j)

/-- The hold h still survives when the cells in done have been closed. -/
def Survives (done : ℕ → Prop) (h : Option ℕ × ℕ) : Prop := ∀ o, h.1 = some o → ¬ done o

/-- f is the network after exactly the cells in done have been closed. -/
structure Rep (done : ℕ → Prop) (f : Forest) : Prop where
  one : OneReceipt f
  lt : ∀ j, done j → j < N.K
  fans : ∀ r, r ∈ f.fans ↔ r.1 < N.K ∧ ¬ done r.1 ∧ r.2 = N.coh r.1
  live : ∀ c, c ∈ f.live ↔ done c ∨ ∃ j, j < N.K ∧ ¬ done j ∧ c ∈ N.coh j
  bonds : ∀ b, b ∈ f.bonds ↔ ∃ h ∈ N.holds, Survives done h ∧ b = N.bondOf h

variable {N}

theorem mem_coh {t c : ℕ} : c ∈ N.coh t ↔ c = N.K + 2 * t ∨ c = N.K + 2 * t + 1 := by
  simp [coh]

theorem pin_mem (t : ℕ) : N.pin t ∈ N.coh t := by simp [pin, coh]

theorem pin_mem_iff {s t : ℕ} : N.pin s ∈ N.coh t ↔ s = t := by
  rw [mem_coh]; unfold pin; om

theorem coh_inj {s t c : ℕ} (hs : c ∈ N.coh s) (ht : c ∈ N.coh t) : s = t := by
  rw [mem_coh] at hs ht; om

theorem le_of_mem_coh {t c : ℕ} (h : c ∈ N.coh t) : N.K ≤ c := by
  rw [mem_coh] at h; om

theorem Rep.receipt_eq {done : ℕ → Prop} {f : Forest} (hr : N.Rep done f) {j : ℕ}
    (hj : j < N.K) (hd : ¬ done j) : receipt f j = some (N.coh j) :=
  (receipt_iff_mem hr.one).2 ((hr.fans _).2 ⟨hj, hd, rfl⟩)

/-- The guard of a cell, read off the network. -/
theorem Rep.isOpen_iff (hv : N.Valid) {done : ℕ → Prop} {f : Forest} (hr : N.Rep done f)
    (j : ℕ) : N.isOpen f j = true ↔
      j < N.K ∧ ¬ done j ∧ ∀ h ∈ N.holds, h.2 = j → ¬ Survives done h := by
  unfold isOpen
  rw [enabled_iff]
  constructor
  · rintro ⟨D, hD, -, -, hb⟩
    obtain ⟨hj, hd, hDe⟩ := (hr.fans _).1 (lookup_eq_some_mem hD)
    simp only at hDe
    subst hDe
    refine ⟨hj, hd, fun h hh ht hs => ?_⟩
    subst ht
    rcases hb _ ((hr.bonds _).2 ⟨h, hh, hs, rfl⟩) with h1 | h1
    · exact ((hv h hh).2 _ h1).2 rfl
    · exact h1 _ (pin_mem _) (by simp [bondOf])
  · rintro ⟨hj, hd, hb⟩
    refine ⟨_, hr.receipt_eq hj hd, fun _ => Iff.rfl,
      fun c hc => (hr.live c).2 (Or.inr ⟨j, hj, hd, hc⟩), fun b hbm => ?_⟩
    obtain ⟨h, hh, hs, rfl⟩ := (hr.bonds b).1 hbm
    refine Or.inr fun c hc hcb => ?_
    simp only [bondOf, List.mem_singleton] at hcb
    subst hcb
    exact hb h hh (pin_mem_iff.1 hc) hs

theorem Rep.close {done : ℕ → Prop} {f : Forest} (hr : N.Rep done f) {j : ℕ}
    (hj : j < N.K) (hd : ¬ done j) :
    N.Rep (fun i => i = j ∨ done i) (closeAt f j (N.coh j)) where
  one := hr.one.sublist ((List.filter_sublist).map _)
  lt i hi := hi.elim (fun e => e ▸ hj) (hr.lt i)
  fans r := by
    rw [mem_closeAt_fans, hr.fans]
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, fun h => h.elim d b, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, fun h => b (Or.inr h), c⟩, fun h => b (Or.inl h)⟩
  live c := by
    rw [mem_closeAt_live, hr.live]
    constructor
    · rintro (rfl | ⟨h | ⟨i, hi, hdi, hc⟩, hn⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨i, hi, fun h => h.elim (fun e => hn (e ▸ hc)) hdi, hc⟩
    · rintro ((rfl | h) | ⟨i, hi, hdi, hc⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨Or.inl h, fun hc => ?_⟩
        have := hr.lt c h; have := le_of_mem_coh hc; om
      · exact Or.inr ⟨Or.inr ⟨i, hi, fun h => hdi (Or.inr h), hc⟩,
          fun hc' => hdi (Or.inl (coh_inj hc hc'))⟩
  bonds b := by
    rw [mem_closeAt_bonds, hr.bonds]
    constructor
    · rintro ⟨⟨h, hh, hs, rfl⟩, hn⟩
      exact ⟨h, hh, fun o ho hd' => hd'.elim (fun e => hn (by simp [bondOf, ho, e])) (hs o ho), rfl⟩
    · rintro ⟨h, hh, hs, rfl⟩
      exact ⟨⟨h, hh, fun o ho hd' => hs o ho (Or.inr hd'), rfl⟩,
        fun e => hs j e (Or.inl rfl)⟩

theorem Rep.congr {d d' : ℕ → Prop} {f : Forest} (hr : N.Rep d f) (h : ∀ i, d i ↔ d' i) :
    N.Rep d' f := by
  have : d = d' := funext fun i => propext (h i)
  exact this ▸ hr

/-! ### Runs of token returns -/

variable (N) in
/-- One accepted Return of a token cell, through the live graph's own step. -/
def TokStep (f g : Forest) : Prop :=
  ∃ j, j < N.K ∧ j ∉ N.exits ∧ step f (.ret j (N.coh j)) = some g

variable (N) in
/-- No token return is enabled. -/
def Quiescent (f : Forest) : Prop := ∀ j, j < N.K → j ∉ N.exits → N.isOpen f j = false

variable (N) in
/-- States reachable by token returns in any order. -/
def Reach (f g : Forest) : Prop := Relation.ReflTransGen N.TokStep f g

theorem step_ret {f : Forest} {j : ℕ} (ho : N.isOpen f j = true)
    (hD : receipt f j = some (N.coh j)) :
    step f (.ret j (N.coh j)) = some (closeAt f j (N.coh j)) := by
  unfold isOpen at ho; simp [step, ho, hD]

theorem Rep.tokStep (hv : N.Valid) {done : ℕ → Prop} {f g : Forest} (hr : N.Rep done f)
    (hs : N.TokStep f g) :
    ∃ j, j ∉ N.exits ∧ N.isOpen f j = true ∧ N.Rep (fun i => i = j ∨ done i) g := by
  obtain ⟨j, hj, hx, hs⟩ := hs
  rcases step_cases hs with ⟨_, _, e, -⟩ | ⟨_, e, -⟩ | ⟨v, C, D, e, he, hD, rfl⟩
  · cases e
  · cases e
  · cases e
    have hd := ((hr.isOpen_iff hv j).1 he).2.1
    rw [hr.receipt_eq hj hd] at hD
    cases hD
    exact ⟨j, hx, he, hr.close hj hd⟩

theorem Rep.reach (hv : N.Valid) {done : ℕ → Prop} {f g : Forest} (hr : N.Rep done f)
    (hs : N.Reach f g) :
    ∃ d', N.Rep d' g ∧ (∀ i, done i → d' i) ∧ ∀ i, d' i → done i ∨ i ∉ N.exits := by
  induction hs with
  | refl => exact ⟨done, hr, fun _ h => h, fun _ h => Or.inl h⟩
  | tail _ hst ih =>
    obtain ⟨d', hr', h1, h2⟩ := ih
    obtain ⟨j, hx, -, hr''⟩ := hr'.tokStep hv hst
    exact ⟨_, hr'', fun i h => Or.inr (h1 i h),
      fun i h => h.elim (fun e => Or.inr (e ▸ hx)) (h2 i)⟩

/-! ### An executable maximal run -/

variable (N) in
/-- The first enabled token in the given sweep order. -/
def pickTok (order : List ℕ) (f : Forest) : Option ℕ :=
  order.find? fun j => decide (j < N.K) && !mem j N.exits && N.isOpen f j

variable (N) in
def settleAux (order : List ℕ) : ℕ → Forest → Forest
  | 0, f => f
  | n + 1, f => match N.pickTok order f with
    | none => f
    | some j => settleAux order n (closeAt f j (N.coh j))

variable (N) in
/-- Run token returns in the sweep order until none is enabled. -/
def settle (order : List ℕ) (f : Forest) : Forest := N.settleAux order N.K f

theorem pickTok_some {order : List ℕ} {f : Forest} {j : ℕ} (h : N.pickTok order f = some j) :
    j < N.K ∧ j ∉ N.exits ∧ N.isOpen f j = true := by
  have := List.find?_some h
  simpa [mem, and_assoc] using this

theorem pickTok_none {order : List ℕ} (hcov : ∀ j, j < N.K → j ∈ order) {f : Forest}
    (h : N.pickTok order f = none) : N.Quiescent f := by
  intro j hj hx
  have := List.find?_eq_none.1 h j (hcov j hj)
  simpa [mem, hj, hx] using this

theorem length_fans_closeAt {f : Forest} {j : ℕ} {D : List Addr} (h : (j, D) ∈ f.fans) :
    (closeAt f j D).fans.length < f.fans.length :=
  List.length_filter_lt_length_iff_exists.2 ⟨(j, D), h, by simp⟩

theorem settleAux_spec (hv : N.Valid) {order : List ℕ} (hcov : ∀ j, j < N.K → j ∈ order) :
    ∀ (n : ℕ) {done : ℕ → Prop} {f : Forest}, N.Rep done f → f.fans.length ≤ n →
      N.Reach f (N.settleAux order n f) ∧ N.Quiescent (N.settleAux order n f)
  | 0, done, f, hr, hn => by
    refine ⟨Relation.ReflTransGen.refl, fun j _ _ => ?_⟩
    rw [Bool.eq_false_iff]
    intro ho
    obtain ⟨hj, hd, -⟩ := (hr.isOpen_iff hv j).1 ho
    have := List.length_pos_of_mem (lookup_eq_some_mem (hr.receipt_eq hj hd))
    om
  | n + 1, done, f, hr, hn => by
    simp only [settleAux]
    cases hp : N.pickTok order f with
    | none => exact ⟨Relation.ReflTransGen.refl, pickTok_none hcov hp⟩
    | some j =>
      obtain ⟨hj, hx, ho⟩ := pickTok_some hp
      have hd := ((hr.isOpen_iff hv j).1 ho).2.1
      have hD := hr.receipt_eq hj hd
      have hl := length_fans_closeAt (lookup_eq_some_mem hD)
      obtain ⟨h1, h2⟩ := settleAux_spec hv hcov n (hr.close hj hd) (by om)
      exact ⟨Relation.ReflTransGen.head ⟨j, hj, hx, step_ret ho hD⟩ h1, h2⟩

/-! ### Loading the network with legal moves -/

variable (N) in
/-- Open the first j cells. -/
def openUpTo : ℕ → Forest
  | 0 => seeds N.K
  | j + 1 => splitAt (openUpTo j) .D j

theorem openUpTo_wf (j : ℕ) (hj : j ≤ N.K) : WF (N.openUpTo j) := by
  induction j with
  | zero => exact wf_seeds _
  | succ j ih =>
    have hm : ∀ k, k ≤ N.K → ∀ i, k ≤ i → i < N.K → i ∈ (N.openUpTo k).live := by
      intro k
      induction k with
      | zero => intro _ i _ hi; simpa [openUpTo, seeds] using hi
      | succ k ihk =>
        intro hk i h1 h2
        simp only [openUpTo, splitAt, List.mem_append]
        exact Or.inl ((List.mem_erase_of_ne (by om)).2 (ihk (by om) i (by om) h2))
    exact wf_splitAt (ih (by om)) .D (hm j (by om) j le_rfl (by om))

theorem openUpTo_spec (j : ℕ) : j ≤ N.K →
    (N.openUpTo j).next = N.K + 2 * j ∧ (N.openUpTo j).bonds = [] ∧
    OneReceipt (N.openUpTo j) ∧
    (∀ r, r ∈ (N.openUpTo j).fans ↔ r.1 < j ∧ r.2 = N.coh r.1) ∧
    ∀ c, c ∈ (N.openUpTo j).live ↔ (j ≤ c ∧ c < N.K) ∨ ∃ i, i < j ∧ c ∈ N.coh i := by
  induction j with
  | zero =>
    intro _
    refine ⟨rfl, rfl, List.nodup_nil, fun r => by simp [openUpTo, seeds], fun c => ?_⟩
    simp [openUpTo, seeds]
  | succ j ih0 =>
    intro hj
    obtain ⟨hn, hb, ho, hf, hl⟩ := ih0 (by om)
    have hc : fresh (N.openUpTo j).next (arity .D) = N.coh j := by
      rw [hn]; rfl
    simp only [openUpTo, splitAt, hc]
    refine ⟨by rw [hn]; simp [arity]; om, hb, ?_, fun r => ?_, fun c => ?_⟩
    · refine List.nodup_cons.2 ⟨fun hm => ?_, ho⟩
      obtain ⟨r, hr, e⟩ := List.mem_map.1 hm
      have := ((hf r).1 hr).1
      simp at e; om
    · rw [List.mem_cons, hf]
      constructor
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨by simp, rfl⟩
        · exact ⟨by om, b⟩
      · rintro ⟨a, b⟩
        by_cases e : r.1 = j
        · left; obtain ⟨u, D⟩ := r; simp only at e b; subst e b; rfl
        · right; exact ⟨by om, b⟩
    · have hjm : j ∈ (N.openUpTo j).live := (hl j).2 (Or.inl ⟨le_rfl, by om⟩)
      have hnd : (N.openUpTo j).live.Nodup := by
        exact openUpTo_wf j (by om) |>.live_nodup
      rw [List.mem_append, hnd.mem_erase_iff, hl]
      constructor
      · rintro (⟨hne, h | ⟨i, hi, h⟩⟩ | h)
        · exact Or.inl ⟨by om, h.2⟩
        · exact Or.inr ⟨i, by om, h⟩
        · exact Or.inr ⟨j, by om, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inl ⟨by om, Or.inl ⟨by om, h.2⟩⟩
        · by_cases e : i = j
          · exact Or.inr (e ▸ h)
          · have := le_of_mem_coh h
            exact Or.inl ⟨by om, Or.inr ⟨i, by om, h⟩⟩

/-- Installing a list of valid single-endpoint bonds adds exactly those bonds. -/
theorem install (B : List Bond) : ∀ f : Forest, (∀ b ∈ f.bonds, b.ends.length = 1) →
    (∀ b ∈ B, ∃ c, b.ends = [c] ∧ c ∈ f.live ∧ ∀ o, b.owner = some o → present f o = true) →
    legal f (B.map Move.bond) = true ∧
    (exec f (B.map Move.bond)).live = f.live ∧ (exec f (B.map Move.bond)).fans = f.fans ∧
    ∀ b, b ∈ (exec f (B.map Move.bond)).bonds ↔ b ∈ f.bonds ∨ b ∈ B := by
  induction B with
  | nil => intro f _ _; simp [legal, exec]
  | cons b B ih =>
    intro f h1 hB
    obtain ⟨c, hc, hcl, ho⟩ := hB b (by simp)
    have hok : (step f (.bond b)).isSome = true :=
      step_bond_iff.2 ⟨by simp [hc], by simp [hc, hcl], ho⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hok
    have key : g.live = f.live ∧ g.fans = f.fans ∧ ∀ b', b' ∈ g.bonds ↔ b' ∈ f.bonds ∨ b' = b := by
      have hg' := hg
      simp only [step] at hg'
      split_ifs at hg' with _ h2
      · cases hg'
        refine ⟨rfl, rfl, fun b' => ⟨Or.inl, ?_⟩⟩
        rintro (h | rfl)
        · exact h
        · obtain ⟨b'', hm, hs⟩ := List.any_eq_true.1 h2
          obtain ⟨e1, e2⟩ := sameBond_iff.1 hs
          obtain ⟨d, hd⟩ := List.length_eq_one_iff.1 (h1 b'' hm)
          rw [hc, hd] at e2
          have : c = d := by simpa using (e2 c).1 (by simp)
          have : b' = b'' := by
            cases b'; cases b''; simp_all
          exact this ▸ hm
      · cases hg'
        exact ⟨rfl, rfl, fun b' => by simp [or_comm]⟩
    obtain ⟨gl, gf, gb⟩ := key
    have hpres : ∀ o, present g o = present f o := fun o => by simp [present, receipt, gl, gf]
    obtain ⟨a1, a2, a3, a4⟩ := ih g
      (fun b' hb' => ((gb b').1 hb').elim (h1 b') (fun e => by simp [e, hc]))
      (fun b' hb' => by simpa [gl, hpres] using hB b' (List.mem_cons_of_mem _ hb'))
    simp only [List.map_cons, legal, exec, hg, Option.getD_some]
    refine ⟨a1, a2.trans gl, a3.trans gf, fun b' => ?_⟩
    rw [a4, gb]; simp [or_assoc]

theorem exec_append (f : Forest) (ms ns : List Move) : exec f (ms ++ ns) = exec (exec f ms) ns := by
  induction ms generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem legal_append (f : Forest) (ms ns : List Move) :
    legal f (ms ++ ns) = (legal f ms && legal (exec f ms) ns) := by
  induction ms generalizing f with
  | nil => simp [legal, exec]
  | cons x xs ih =>
    simp only [List.cons_append, legal, exec]
    cases step f x with
    | none => rfl
    | some g => exact ih g

theorem openUpTo_legal : ∀ j, j ≤ N.K →
    legal (seeds N.K) ((List.range j).map fun i => Move.split .D i) = true ∧
    exec (seeds N.K) ((List.range j).map fun i => Move.split .D i) = N.openUpTo j := by
  intro j
  induction j with
  | zero => intro _; simp [legal, exec, openUpTo]
  | succ j ih =>
    intro hj
    obtain ⟨a, b⟩ := ih (by om)
    have hm : j ∈ (N.openUpTo j).live :=
      ((openUpTo_spec j (by om)).2.2.2.2 j).2 (Or.inl ⟨le_rfl, by om⟩)
    rw [List.range_succ, List.map_append, legal_append, exec_append, a, b]
    simp [legal, exec, step, mem, hm, openUpTo]

variable (N) in
def buildMoves : List Move :=
  (List.range N.K).map (fun i => Move.split .D i) ++ (N.holds.map N.bondOf).map Move.bond

variable (N) in
/-- The loaded network. -/
def load : Forest := exec (N.openUpTo N.K) ((N.holds.map N.bondOf).map Move.bond)

theorem load_spec (hv : N.Valid) :
    N.Rep (fun _ => False) N.load ∧ (N.load).fans.length = N.K ∧
    legal (seeds N.K) N.buildMoves = true ∧ exec (seeds N.K) N.buildMoves = N.load := by
  obtain ⟨-, hb, ho, hf, hl⟩ := openUpTo_spec (N := N) N.K le_rfl
  obtain ⟨a1, a2, a3, a4⟩ := install (N.holds.map N.bondOf) (N.openUpTo N.K) (by simp [hb]) (by
    intro b hbm
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hbm
    refine ⟨_, rfl, (hl _).2 (Or.inr ⟨h.2, (hv h hh).1, pin_mem _⟩), fun o ho' => ?_⟩
    have : receipt (N.openUpTo N.K) o = some (N.coh o) :=
      (receipt_iff_mem ho).2 ((hf _).2 ⟨((hv h hh).2 o ho').1, rfl⟩)
    simp [present, this])
  have hlen : (N.openUpTo N.K).fans.length = N.K := by
    have : ∀ j, (N.openUpTo j).fans.length = j := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => simp [openUpTo, splitAt, ih]
    exact this _
  obtain ⟨l1, l2⟩ := openUpTo_legal (N := N) N.K le_rfl
  have app : ∀ (ms ns : List Move) (f : Forest),
      legal f (ms ++ ns) = (legal f ms && legal (exec f ms) ns) ∧
      exec f (ms ++ ns) = exec (exec f ms) ns := by
    intro ms ns
    induction ms with
    | nil => intro f; simp [legal, exec]
    | cons x xs ih =>
      intro f
      simp only [List.cons_append, legal, exec]
      cases step f x <;> simp [ih]
  refine ⟨⟨?_, fun _ h => h.elim, fun r => ?_, fun c => ?_, fun b => ?_⟩, ?_, ?_, ?_⟩
  · unfold OneReceipt load; rw [a3]; exact ho
  · unfold load; rw [a3, hf]; simp
  · unfold load; rw [a2, hl]; simp
  · unfold load; rw [a4, hb]
    simp only [List.not_mem_nil, false_or, List.mem_map]
    exact ⟨fun ⟨h, hh, e⟩ => ⟨h, hh, fun _ _ h => h, e.symm⟩, fun ⟨h, hh, _, e⟩ => ⟨h, hh, e.symm⟩⟩
  · unfold load; rw [a3, hlen]
  · rw [buildMoves, legal_append, l1, l2, a1]; rfl
  · rw [buildMoves, exec_append, l2]; rfl

theorem wf_load (hv : N.Valid) : WF N.load := by
  rw [← (load_spec hv).2.2.2]; exact wf_exec (wf_seeds _) _

theorem settle_spec (hv : N.Valid) {order : List ℕ} (hcov : ∀ j, j < N.K → j ∈ order) :
    N.Reach N.load (N.settle order N.load) ∧ N.Quiescent (N.settle order N.load) :=
  settleAux_spec hv hcov N.K (load_spec hv).1 (load_spec hv).2.1.le

end Net
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

open Net

/-! ## 2. Rails and the comparator -/

/-- One rail. Cell base is the exit, the L left tokens start at base+1 and the R right
tokens start at rb. -/
structure Rail where
  base : ℕ
  L : ℕ
  R : ℕ
  rb : ℕ

namespace Rail
variable (r : Rail)
def exit : ℕ := r.base
def left (i : ℕ) : ℕ := r.base + 1 + i
def right (i : ℕ) : ℕ := r.rb + i
def size : ℕ := r.rb + r.R - r.base

/-- The supplied zipper: the i-th left token is mated with the i-th right token. -/
def holder (i : ℕ) : Option ℕ := if i < r.R then some (r.right i) else none

def holds : List (Option ℕ × ℕ) :=
  (List.range r.L).flatMap fun i => [(some (r.left i), r.exit), (r.holder i, r.left i)]

variable {r}
theorem mem_holds {h : Option ℕ × ℕ} : h ∈ r.holds ↔
    ∃ i, i < r.L ∧ (h = (some (r.left i), r.exit) ∨ h = (r.holder i, r.left i)) := by
  simp [holds]
end Rail

def railA (P Q : ℕ) : Rail := ⟨0, P, Q, 1 + P⟩
def railB (P Q : ℕ) : Rail := ⟨1 + P + Q, Q + 1, P, 1 + P + Q + 1 + (Q + 1)⟩

/-- The two complementary rails in one network. -/
def circuit (P Q : ℕ) : Net :=
  ⟨1 + P + Q + (1 + (Q + 1) + P), (railA P Q).holds ++ (railB P Q).holds, [0, 1 + P + Q]⟩

/-- The rail r sits inside the network N, and every hold touching its cells is its own. -/
structure Placed (N : Net) (r : Rail) : Prop where
  ord : r.base + 1 + r.L ≤ r.rb
  fits : r.base + r.size ≤ N.K
  sub : ∀ h ∈ r.holds, h ∈ N.holds
  own : ∀ h ∈ N.holds, r.base ≤ h.2 → h.2 < r.base + r.size → h ∈ r.holds
  exit_mem : r.exit ∈ N.exits
  tok : ∀ j, r.base < j → j < r.base + r.size → j ∉ N.exits

theorem Rail.holds_range {r : Rail} (hord : r.base + 1 + r.L ≤ r.rb) {h : Option ℕ × ℕ} (hh : h ∈ r.holds) :
    r.base ≤ h.2 ∧ h.2 < r.base + r.size ∧
      ∀ o, h.1 = some o → r.base < o ∧ o < r.base + r.size ∧ o ≠ h.2 := by
  obtain ⟨i, hi, rfl | rfl⟩ := Rail.mem_holds.1 hh
  · simp only [Rail.exit, Rail.left, Rail.size, Option.some.injEq]
    exact ⟨by omega, by omega, fun o ho => by omega⟩
  · by_cases hm : i < r.R
    · simp only [Rail.holder, hm, ite_true, Rail.right, Rail.left, Rail.size, Option.some.injEq]
      exact ⟨by omega, by omega, fun o ho => by omega⟩
    · simp only [Rail.holder, hm, ite_false, Rail.left, Rail.size]
      exact ⟨by omega, by omega, fun o ho => by cases ho⟩

theorem circuit_valid (P Q : ℕ) : (circuit P Q).Valid := by
  intro h hh
  rcases List.mem_append.1 hh with hh | hh <;>
  · obtain ⟨a, b, c⟩ := Rail.holds_range (by simp only [railA, railB]; omega) hh
    simp only [railA, railB, Rail.size, circuit] at *
    exact ⟨by omega, fun o ho => ⟨by have := c o ho; omega, (c o ho).2.2⟩⟩

theorem placedA (P Q : ℕ) : Placed (circuit P Q) (railA P Q) where
  ord := by simp only [railA, railB]; omega
  fits := by simp only [circuit, railA, Rail.size]; omega
  sub h hh := List.mem_append_left _ hh
  own h hh _ h2 := by
    rcases List.mem_append.1 hh with hh | hh
    · exact hh
    · have := (Rail.holds_range (by simp only [railA, railB]; omega) hh).1
      simp only [railA, railB, Rail.size] at *; omega
  exit_mem := by simp [circuit, railA, Rail.exit]
  tok j h1 h2 := by
    simp only [circuit, railA, Rail.size, List.mem_cons, List.not_mem_nil, or_false] at *; omega

theorem placedB (P Q : ℕ) : Placed (circuit P Q) (railB P Q) where
  ord := by simp only [railA, railB]; omega
  fits := by simp only [circuit, railB, Rail.size]; omega
  sub h hh := List.mem_append_right _ hh
  own h hh h1 _ := by
    rcases List.mem_append.1 hh with hh | hh
    · have := (Rail.holds_range (by simp only [railA, railB]; omega) hh).2.1
      simp only [railA, railB, Rail.size] at *; omega
    · exact hh
  exit_mem := by simp [circuit, railB, Rail.exit]
  tok j h1 h2 := by
    simp only [circuit, railB, Rail.size, List.mem_cons, List.not_mem_nil, or_false] at *; omega

namespace Placed
variable {N : Net} {r : Rail} {done : ℕ → Prop} {f : Forest}

theorem right_open (hp : Placed N r) (hv : N.Valid) (hr : N.Rep done f) {i : ℕ} (hi : i < r.R) :
    N.isOpen f (r.right i) = true ↔ ¬ done (r.right i) := by
  have hf := hp.fits
  have hord := hp.ord
  simp only [Rail.size] at hf
  rw [hr.isOpen_iff hv]
  refine ⟨fun h => h.2.1, fun hd => ⟨by simp only [Rail.right]; omega, hd, fun h hh ht => ?_⟩⟩
  have := hp.own h hh (by simp only [Rail.right] at ht; omega) (by simp only [Rail.right, Rail.size] at *; omega)
  obtain ⟨k, hk, rfl | rfl⟩ := Rail.mem_holds.1 this <;>
    simp only [Rail.right, Rail.left, Rail.exit] at ht <;> omega

/-- A left token's guard reads only its local hold. -/
theorem left_open (hp : Placed N r) (hv : N.Valid) (hr : N.Rep done f) {i : ℕ} (hi : i < r.L) :
    N.isOpen f (r.left i) = true ↔ ¬ done (r.left i) ∧ i < r.R ∧ done (r.right i) := by
  have hf := hp.fits
  have hord := hp.ord
  simp only [Rail.size] at hf
  rw [hr.isOpen_iff hv]
  constructor
  · rintro ⟨-, hd, hb⟩
    have := hb _ (hp.sub _ (Rail.mem_holds.2 ⟨i, hi, Or.inr rfl⟩)) rfl
    refine ⟨hd, ?_⟩
    by_cases hm : i < r.R
    · refine ⟨hm, ?_⟩
      by_contra hn
      exact this fun o ho => by
        simp only [Rail.holder, hm, ite_true, Option.some.injEq] at ho; exact ho ▸ hn
    · exact absurd (fun o ho => by simp [Rail.holder, hm] at ho) this
  · rintro ⟨hd, hm, hrd⟩
    refine ⟨by simp only [Rail.left]; omega, hd, fun h hh ht hs => ?_⟩
    have := hp.own h hh (by simp only [Rail.left] at ht; omega) (by simp only [Rail.left, Rail.size] at *; omega)
    obtain ⟨k, hk, rfl | rfl⟩ := Rail.mem_holds.1 this
    · simp only [Rail.left, Rail.exit] at ht; omega
    · have : k = i := by simp only [Rail.left] at ht; omega
      subst this
      exact hs _ (by simp [Rail.holder, hm]) hrd

/-- The exit's guard reads the aggregate: no left token survives. -/
theorem exit_open (hp : Placed N r) (hv : N.Valid) (hr : N.Rep done f) :
    N.isOpen f r.exit = true ↔ ¬ done r.exit ∧ ∀ i, i < r.L → done (r.left i) := by
  have hf := hp.fits
  have hord := hp.ord
  simp only [Rail.size] at hf
  rw [hr.isOpen_iff hv]
  constructor
  · rintro ⟨-, hd, hb⟩
    refine ⟨hd, fun i hi => ?_⟩
    by_contra hn
    exact hb _ (hp.sub _ (Rail.mem_holds.2 ⟨i, hi, Or.inl rfl⟩)) rfl
      fun o ho => by simp only [Option.some.injEq] at ho; exact ho ▸ hn
  · rintro ⟨hd, hall⟩
    refine ⟨by simp only [Rail.exit]; omega, hd, fun h hh ht hs => ?_⟩
    have := hp.own h hh (by simp only [Rail.exit] at ht; omega) (by simp only [Rail.exit, Rail.size] at *; omega)
    obtain ⟨k, hk, rfl | rfl⟩ := Rail.mem_holds.1 this
    · exact hs _ rfl (hall k hk)
    · simp only [Rail.left, Rail.exit] at ht; omega

end Placed

/-- Invariant of every reachable state: an unmatched left token is never closed, and a
closed left token was released by its mate. -/
def RailInv (r : Rail) (done : ℕ → Prop) : Prop :=
  ¬ done r.exit ∧ ∀ i, i < r.L → done (r.left i) → i < r.R ∧ done (r.right i)

theorem RailInv.step {N : Net} {r : Rail} (hp : Placed N r) (hv : N.Valid) {done : ℕ → Prop}
    {f : Forest} (hr : N.Rep done f) (hI : RailInv r done) {j : ℕ} (hx : j ∉ N.exits)
    (ho : N.isOpen f j = true) : RailInv r fun i => i = j ∨ done i := by
  refine ⟨fun h => h.elim (fun e => hx (e ▸ hp.exit_mem)) hI.1, fun i hi h => ?_⟩
  rcases h with rfl | h
  · obtain ⟨-, a, b⟩ := (hp.left_open hv hr hi).1 ho
    exact ⟨a, Or.inr b⟩
  · obtain ⟨a, b⟩ := hI.2 i hi h
    exact ⟨a, Or.inr b⟩

/-- After a maximal run exactly the matched left tokens and all right tokens are closed. -/
theorem RailInv.final {N : Net} {r : Rail} (hp : Placed N r) (hv : N.Valid) {done : ℕ → Prop}
    {f : Forest} (hr : N.Rep done f) (hI : RailInv r done) (hq : N.Quiescent f) :
    (∀ i, i < r.R → done (r.right i)) ∧ (∀ i, i < r.L → (done (r.left i) ↔ i < r.R)) ∧
      (N.isOpen f r.exit = true ↔ r.L ≤ r.R) := by
  have hf := hp.fits
  have hord := hp.ord
  simp only [Rail.size] at hf
  have hR : ∀ i, i < r.R → done (r.right i) := by
    intro i hi
    by_contra hn
    have := hq (r.right i) (by simp only [Rail.right]; omega)
      (hp.tok _ (by simp only [Rail.right]; omega) (by simp only [Rail.right, Rail.size]; omega))
    rw [(hp.right_open hv hr hi).2 hn] at this; cases this
  have hL : ∀ i, i < r.L → (done (r.left i) ↔ i < r.R) := by
    intro i hi
    refine ⟨fun h => (hI.2 i hi h).1, fun hm => ?_⟩
    by_contra hn
    have := hq (r.left i) (by simp only [Rail.left]; omega)
      (hp.tok _ (by simp only [Rail.left]; omega) (by simp only [Rail.left, Rail.size]; omega))
    rw [(hp.left_open hv hr hi).2 ⟨hn, hm, hR i hm⟩] at this; cases this
  refine ⟨hR, hL, ?_⟩
  rw [hp.exit_open hv hr]
  exact ⟨fun h => by
    by_contra hn
    have := (hL r.R (by omega)).1 (h.2 r.R (by omega)); omega,
    fun h => ⟨hI.1, fun i hi => (hL i hi).2 (by omega)⟩⟩

def load (P Q : ℕ) : Forest := (circuit P Q).load
def exitA (P Q : ℕ) (f : Forest) : Bool := (circuit P Q).isOpen f (railA P Q).exit
def exitB (P Q : ℕ) (f : Forest) : Bool := (circuit P Q).isOpen f (railB P Q).exit

/-- g is reached from the loaded comparator by token returns in some order. -/
def Reachable (P Q : ℕ) (g : Forest) : Prop := (circuit P Q).Reach (load P Q) g
def Maximal (P Q : ℕ) (g : Forest) : Prop := Reachable P Q g ∧ (circuit P Q).Quiescent g

theorem load_legal (P Q : ℕ) :
    legal (seeds (circuit P Q).K) (circuit P Q).buildMoves = true ∧
    exec (seeds (circuit P Q).K) (circuit P Q).buildMoves = load P Q ∧ WF (load P Q) :=
  ⟨(load_spec (circuit_valid P Q)).2.2.1, (load_spec (circuit_valid P Q)).2.2.2,
    wf_load (circuit_valid P Q)⟩

theorem Reachable.inv {P Q : ℕ} {g : Forest} (h : Reachable P Q g) :
    ∃ done, (circuit P Q).Rep done g ∧ RailInv (railA P Q) done ∧ RailInv (railB P Q) done := by
  induction h with
  | refl => exact ⟨_, (load_spec (circuit_valid P Q)).1, ⟨id, fun _ _ h => h.elim⟩,
      ⟨id, fun _ _ h => h.elim⟩⟩
  | tail _ hs ih =>
    obtain ⟨d, hr, a, b⟩ := ih
    have hv := circuit_valid P Q
    obtain ⟨j, hx, ho, hr'⟩ := hr.tokStep hv hs
    exact ⟨_, hr', a.step (placedA P Q) hv hr hx ho, b.step (placedB P Q) hv hr hx ho⟩

/-- Soundness at every reachable state, finished or not. -/
theorem reachable_sound {P Q : ℕ} {g : Forest} (h : Reachable P Q g) :
    (exitA P Q g = true → P ≤ Q) ∧ (exitB P Q g = true → Q + 1 ≤ P) := by
  obtain ⟨d, hr, a, b⟩ := h.inv
  have hv := circuit_valid P Q
  constructor
  · intro ho
    by_contra hn0
    have hn : Q < P := by omega
    have := (a.2 Q hn ((((placedA P Q).exit_open hv hr).1 ho).2 Q hn)).1
    exact lt_irrefl _ this
  · intro ho
    by_contra hn
    have hP : P < (railB P Q).L := by simp only [railB]; omega
    have := (b.2 P hP ((((placedB P Q).exit_open hv hr).1 ho).2 P hP)).1
    exact lt_irrefl _ this

theorem reachable_never_both {P Q : ℕ} {g : Forest} (h : Reachable P Q g) :
    ¬ (exitA P Q g = true ∧ exitB P Q g = true) := fun ⟨x, y⟩ => by
  have := (reachable_sound h).1 x; have := (reachable_sound h).2 y; omega

/-- Main correctness theorem: after every maximal run, in any order, the first exit is
enabled exactly when P ≤ Q and the second exactly when Q + 1 ≤ P. -/
theorem maximal_correct {P Q : ℕ} {g : Forest} (h : Maximal P Q g) :
    (exitA P Q g = true ↔ P ≤ Q) ∧ (exitB P Q g = true ↔ Q + 1 ≤ P) := by
  obtain ⟨d, hr, a, b⟩ := h.1.inv
  exact ⟨(a.final (placedA P Q) (circuit_valid P Q) hr h.2).2.2,
    (b.final (placedB P Q) (circuit_valid P Q) hr h.2).2.2⟩

/-- The two tests are complementary: exactly one exit is enabled. -/
theorem maximal_exclusive {P Q : ℕ} {g : Forest} (h : Maximal P Q g) :
    exitB P Q g = !exitA P Q g := by
  obtain ⟨x, y⟩ := maximal_correct h
  have x' : exitA P Q g = decide (P ≤ Q) := by rw [Bool.eq_iff_iff, x, decide_eq_true_eq]
  have y' : exitB P Q g = decide (Q + 1 ≤ P) := by rw [Bool.eq_iff_iff, y, decide_eq_true_eq]
  rw [x', y']; by_cases hle : P ≤ Q <;> simp [hle] <;> omega

/-- The set of closed cells after a maximal run does not depend on the order. -/
def finalDone (P Q : ℕ) (j : ℕ) : Prop :=
  j < (circuit P Q).K ∧ j ≠ 0 ∧ j ≠ 1 + P + Q ∧
    (∀ i, i < P → j = (railA P Q).left i → i < Q) ∧
    ∀ i, i < Q + 1 → j = (railB P Q).left i → i < P

theorem maximal_rep {P Q : ℕ} {g : Forest} (h : Maximal P Q g) :
    (circuit P Q).Rep (finalDone P Q) g := by
  obtain ⟨d, hr, a, b⟩ := h.1.inv
  obtain ⟨aR, aL, -⟩ := a.final (placedA P Q) (circuit_valid P Q) hr h.2
  obtain ⟨bR, bL, -⟩ := b.final (placedB P Q) (circuit_valid P Q) hr h.2
  have a0 := a.1; have b0 := b.1
  simp only [railA, railB, Rail.exit, Rail.left, Rail.right] at aR aL bR bL a0 b0
  refine hr.congr fun j => ?_
  simp only [finalDone, circuit, railA, railB, Rail.left]
  constructor
  · intro hd
    have hK := hr.lt j hd
    simp only [circuit] at hK
    exact ⟨hK, fun e => a0 (e ▸ hd), fun e => b0 (e ▸ hd),
      fun i hi e => (aL i hi).1 (e ▸ hd), fun i hi e => (bL i hi).1 (e ▸ hd)⟩
  · rintro ⟨hK, h0, h1, hA, hB⟩
    by_cases c1 : j ≤ P
    · have := (aL (j - 1) (by omega)).2 (hA (j - 1) (by omega) (by omega))
      rwa [show 0 + 1 + (j - 1) = j by omega] at this
    by_cases c2 : j < 1 + P + Q
    · have := aR (j - 1 - P) (by omega)
      rwa [show 1 + P + (j - 1 - P) = j by omega] at this
    by_cases c3 : j ≤ 1 + P + Q + (Q + 1)
    · have := (bL (j - (2 + P + Q)) (by omega)).2 (hB (j - (2 + P + Q)) (by omega) (by omega))
      rwa [show 1 + P + Q + 1 + (j - (2 + P + Q)) = j by omega] at this
    · have := bR (j - (3 + P + 2 * Q)) (by omega)
      rwa [show 1 + P + Q + 1 + (Q + 1) + (j - (3 + P + 2 * Q)) = j by omega] at this

/-- Confluence: all maximal runs end in the same state key. -/
theorem maximal_confluent {P Q : ℕ} {g g' : Forest} (h : Maximal P Q g) (h' : Maximal P Q g') :
    SameState g g' := by
  have r1 := maximal_rep h; have r2 := maximal_rep h'
  have F : ∀ {x y : Forest}, (circuit P Q).Rep (finalDone P Q) x →
      (circuit P Q).Rep (finalDone P Q) y →
      ∀ v D, receipt x v = some D → ∃ E, receipt y v = some E ∧ ∀ c, c ∈ D ↔ c ∈ E :=
    fun rx ry v D hD => ⟨D, (receipt_iff_mem ry.one).2 ((ry.fans _).2 ((rx.fans _).1
      (lookup_eq_some_mem hD))), fun _ => Iff.rfl⟩
  exact ⟨fun c => (r1.live c).trans (r2.live c).symm, F r1 r2, fun v E hE => (F r2 r1 v E hE).imp fun _ ⟨x, y⟩ => ⟨x, fun c => (y c).symm⟩,
    fun b hb => ⟨b, (r2.bonds b).2 ((r1.bonds b).1 hb), rfl, fun _ => Iff.rfl⟩,
    fun b hb => ⟨b, (r1.bonds b).2 ((r2.bonds b).1 hb), rfl, fun _ => Iff.rfl⟩⟩

/-- Every reachable state extends to a maximal one, so the verdict is forced. -/
theorem reachable_extends {P Q : ℕ} {g : Forest} (h : Reachable P Q g) :
    ∃ g', (circuit P Q).Reach g g' ∧ Maximal P Q g' := by
  obtain ⟨d, hr, -⟩ := h.inv
  obtain ⟨h1, h2⟩ := settleAux_spec (circuit_valid P Q) (order := List.range (circuit P Q).K)
    (fun j hj => List.mem_range.2 hj) g.fans.length hr le_rfl
  exact ⟨_, h1, Relation.ReflTransGen.trans h h1, h2⟩

/-- The executable run, sweeping cells in increasing order. -/
def runCmp (P Q : ℕ) : Forest := (circuit P Q).settle (List.range (circuit P Q).K) (load P Q)

theorem settle_maximal (P Q : ℕ) {order : List ℕ} (hcov : ∀ j, j < (circuit P Q).K → j ∈ order) :
    Maximal P Q ((circuit P Q).settle order (load P Q)) :=
  settle_spec (circuit_valid P Q) hcov

theorem runCmp_maximal (P Q : ℕ) : Maximal P Q (runCmp P Q) :=
  settle_maximal P Q fun _ hj => List.mem_range.2 hj

/-- The verdict read from the first exit: true means P ≤ Q. -/
def verdict (P Q : ℕ) : Bool := exitA P Q (runCmp P Q)

theorem verdict_iff (P Q : ℕ) : verdict P Q = true ↔ P ≤ Q :=
  (maximal_correct (runCmp_maximal P Q)).1

theorem verdict_eq (P Q : ℕ) : verdict P Q = decide (P ≤ Q) := by
  rw [Bool.eq_iff_iff, verdict_iff, decide_eq_true_eq]

theorem runCmp_exitB (P Q : ℕ) : exitB P Q (runCmp P Q) = decide (Q + 1 ≤ P) := by
  rw [Bool.eq_iff_iff, (maximal_correct (runCmp_maximal P Q)).2, decide_eq_true_eq]

theorem sweep_orders_agree (P Q : ℕ) :
    exitA P Q ((circuit P Q).settle (List.range (circuit P Q).K).reverse (load P Q)) = verdict P Q := by
  rw [Bool.eq_iff_iff, verdict_iff]
  exact (maximal_correct (settle_maximal P Q fun _ hj => List.mem_reverse.2 (List.mem_range.2 hj))).1

/-! ### Dispatch on the returned exit -/

/-- Attempt both exit returns; only the enabled one happens. -/
def dispatch (P Q : ℕ) (g : Forest) : Forest :=
  exec g [.ret 0 ((circuit P Q).coh 0), .ret (1 + P + Q) ((circuit P Q).coh (1 + P + Q))]

/-- The host reads which exit source has been restored as a leaf. -/
def returned (P Q : ℕ) (g : Forest) : Option ℕ :=
  if mem 0 g.live then some 0 else if mem (1 + P + Q) g.live then some (1 + P + Q) else none

theorem dispatch_spec {P Q : ℕ} {g : Forest} (h : Maximal P Q g) :
    returned P Q (dispatch P Q g) = some (if P ≤ Q then 0 else 1 + P + Q) ∧
      ¬ (0 ∈ (dispatch P Q g).live ∧ 1 + P + Q ∈ (dispatch P Q g).live) := by
  have hr := maximal_rep h
  have hv := circuit_valid P Q
  have n0 : ¬ finalDone P Q 0 := fun h => h.2.1 rfl
  have n1 : ¬ finalDone P Q (1 + P + Q) := fun h => h.2.2.1 rfl
  have k0 : 0 < (circuit P Q).K := by simp only [circuit]; omega
  have k1 : 1 + P + Q < (circuit P Q).K := by simp only [circuit]; omega
  have notlive : ∀ {d : ℕ → Prop} {x : Forest} {j : ℕ}, (circuit P Q).Rep d x →
      j < (circuit P Q).K → ¬ d j → j ∉ x.live := by
    intro d x j rx hj hd hm
    rcases (rx.live j).1 hm with h | ⟨i, -, -, hc⟩
    · exact hd h
    · have := le_of_mem_coh hc; omega
  obtain ⟨ca, cb⟩ := maximal_correct h
  have ca' : (circuit P Q).isOpen g 0 = true ↔ P ≤ Q := ca
  have cb' : (circuit P Q).isOpen g (1 + P + Q) = true ↔ Q + 1 ≤ P := cb
  by_cases hle : P ≤ Q
  · have s1 := step_ret (ca'.2 hle) (hr.receipt_eq k0 n0)
    have hr2 := hr.close k0 n0
    have : (circuit P Q).isOpen (closeAt g 0 ((circuit P Q).coh 0)) (1 + P + Q) = false := by
      rw [Bool.eq_false_iff]; intro ho
      have := (((placedB P Q).exit_open hv hr2).1 ho).2 P (by simp only [railB]; omega)
      rcases this with e | e
      · simp only [Rail.left, railB] at e; omega
      · have := e.2.2.2.2 P (by omega) rfl; omega
    have s2 : step (closeAt g 0 ((circuit P Q).coh 0)) (.ret (1 + P + Q) ((circuit P Q).coh (1 + P + Q))) = none := by
      unfold isOpen at this; simp [step, this]
    simp only [dispatch, exec, s1, s2, Option.getD_some, Option.getD_none]
    have l0 : 0 ∈ (closeAt g 0 ((circuit P Q).coh 0)).live := (hr2.live 0).2 (Or.inl (Or.inl rfl))
    have l1 := notlive hr2 k1 fun h => h.elim (by omega) n1
    simp [returned, mem, l0, l1, hle]
  · have fa : enabled g 0 ((circuit P Q).coh 0) = false := Bool.eq_false_iff.2 fun e => hle (ca'.1 e)
    have s1 : step g (.ret 0 ((circuit P Q).coh 0)) = none := by simp [step, fa]
    have s2 := step_ret (cb'.2 (by omega)) (hr.receipt_eq k1 n1)
    have hr2 := hr.close k1 n1
    simp only [dispatch, exec, s1, s2, Option.getD_some, Option.getD_none]
    have l1 := (hr2.live (1 + P + Q)).2 (Or.inl (Or.inl rfl))
    have l0 := notlive hr2 k0 fun h => h.elim (by omega) n0
    simp [returned, mem, l0, l1, hle]

/-! ### Controls -/

/-- §10: deleting only the comparison bonds opens both exits. -/
theorem delete_bonds_opens_both {P Q : ℕ} {g : Forest} (h : Reachable P Q g) :
    exitA P Q { g with bonds := [] } = true ∧ exitB P Q { g with bonds := [] } = true := by
  obtain ⟨d, hr, a, b⟩ := h.inv
  have key : ∀ j, j < (circuit P Q).K → ¬ d j → (circuit P Q).isOpen { g with bonds := [] } j = true :=
    fun j hj hd => enabled_iff.2 ⟨_, hr.receipt_eq hj hd, fun _ => Iff.rfl,
      fun c hc => (hr.live c).2 (Or.inr ⟨j, hj, hd, hc⟩), by simp⟩
  exact ⟨key 0 (by simp only [circuit]; omega) a.1,
    key (1 + P + Q) (by simp only [circuit]; omega) b.1⟩

/-- Before any return, the first exit is open only if there are no left tokens. -/
theorem load_exitA (P Q : ℕ) : exitA P Q (load P Q) = true ↔ P = 0 := by
  have := (placedA P Q).exit_open (circuit_valid P Q) (load_spec (circuit_valid P Q)).1
  refine this.trans ⟨fun h => ?_, fun h => ⟨id, fun i hi => ?_⟩⟩
  · by_contra hn; exact h.2 0 (Nat.pos_of_ne_zero hn)
  · simp only [railA] at hi; omega

/-- One release: returning a matched right token enables its left mate. -/
theorem release_step (P Q i : ℕ) (hP : i < P) (hQ : i < Q) :
    (circuit P Q).isOpen (load P Q) ((railA P Q).left i) = false ∧
    (circuit P Q).isOpen (closeAt (load P Q) ((railA P Q).right i)
      ((circuit P Q).coh ((railA P Q).right i))) ((railA P Q).left i) = true := by
  have hr := (load_spec (circuit_valid P Q)).1
  have hv := circuit_valid P Q
  have hk : (railA P Q).right i < (circuit P Q).K := by simp only [circuit, railA, Rail.right]; omega
  refine ⟨Bool.eq_false_iff.2 fun ho => (((placedA P Q).left_open hv hr hP).1 ho).2.2, ?_⟩
  exact ((placedA P Q).left_open hv (hr.close hk id) (i := i) hP).2
    ⟨fun h => h.elim (fun e => by simp only [railA, Rail.left, Rail.right] at e; omega) id, hQ, Or.inl rfl⟩

/-! ## 3. Locality and knowledge through gln's KnowsAt -/

/-- Whether a surviving unowned hold sits on the cell's pin. -/
def pinned (N : Net) (f : Forest) (j : ℕ) : Bool := (recAt f (N.pin j)).holds.any Option.isNone

theorem pinned_iff {N : Net} {done : ℕ → Prop} {f : Forest} (hr : N.Rep done f) (j : ℕ) :
    pinned N f j = true ↔ (none, j) ∈ N.holds := by
  simp only [pinned, recAt, List.any_map, List.any_eq_true, List.mem_filter, mem,
    decide_eq_true_eq, Function.comp_apply, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨b, ⟨hb, hc⟩, ho⟩
    obtain ⟨⟨o, t⟩, hh, -, rfl⟩ := (hr.bonds b).1 hb
    simp only [bondOf, List.mem_singleton] at hc ho
    have := pin_mem_iff.1 (hc ▸ pin_mem (N := N) j)
    subst this ho; exact hh
  · intro hh
    exact ⟨_, ⟨(hr.bonds _).2 ⟨_, hh, fun _ h => (by cases h), rfl⟩, by simp [bondOf]⟩, rfl⟩

/-- The eventual outcome of a rail, read from the local holds of its left tokens alone. -/
def forecast (N : Net) (r : Rail) (f : Forest) : Bool :=
  (List.range r.L).all fun i => !pinned N f (r.left i)

theorem forecast_iff {N : Net} {r : Rail} (hp : Placed N r) {done : ℕ → Prop} {f : Forest}
    (hr : N.Rep done f) : forecast N r f = true ↔ r.L ≤ r.R := by
  have hf := hp.fits
  have hord := hp.ord
  simp only [Rail.size] at hf
  have key : ∀ i, i < r.L → (pinned N f (r.left i) = true ↔ r.R ≤ i) := by
    intro i hi
    rw [pinned_iff hr]
    constructor
    · intro hh
      have := hp.own _ hh (by simp only [Rail.left]; omega) (by simp only [Rail.left, Rail.size]; omega)
      obtain ⟨k, -, e | e⟩ := Rail.mem_holds.1 this
      · cases e
      · simp only [Prod.mk.injEq, Rail.left] at e
        have : i = k := by omega
        subst this
        by_contra hn
        simp [Rail.holder, show i < r.R by omega] at e
    · intro hm
      exact hp.sub _ (Rail.mem_holds.2 ⟨i, hi, Or.inr (by simp [Rail.holder, show ¬ i < r.R by omega])⟩)
  simp only [forecast, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  exact ⟨fun h => by by_contra hn; exact h r.R (by omega) ((key _ (by omega)).2 le_rfl),
    fun h i hi hp' => by have := (key i hi).1 hp'; omega⟩

/-- At every reachable state the local holds of rail A's left tokens foretell the verdict. -/
theorem forecast_eq_verdict {P Q : ℕ} {g : Forest} (h : Reachable P Q g) :
    forecast (circuit P Q) (railA P Q) g = verdict P Q := by
  obtain ⟨d, hr, -⟩ := h.inv
  rw [Bool.eq_iff_iff, forecast_iff (placedA P Q) hr, verdict_iff]; rfl

theorem isOpen_eq_free {N : Net} (hv : N.Valid) {d : ℕ → Prop} {f : Forest} (hr : N.Rep d f)
    {j : ℕ} (hj : j < N.K) : N.isOpen f j = free j (recAt f (N.pin j)) := by
  rw [Bool.eq_iff_iff, hr.isOpen_iff hv, free_iff]
  constructor
  · rintro ⟨-, hd, hb⟩
    refine ⟨(hr.live _).2 (Or.inr ⟨j, hj, hd, pin_mem _⟩), fun b hbm hc => ?_⟩
    obtain ⟨h, hh, hs, rfl⟩ := (hr.bonds b).1 hbm
    simp only [bondOf, List.mem_singleton] at hc
    have hm : N.pin h.2 ∈ N.coh j := hc ▸ pin_mem j
    exact absurd hs (hb h hh (pin_mem_iff.1 hm))
  · rintro ⟨hl, hb⟩
    refine ⟨hj, ?_, fun h hh ht hs => ?_⟩
    · rcases (hr.live _).1 hl with h | ⟨i, -, hd, hc⟩
      · have := hr.lt _ h; have := le_of_mem_coh (pin_mem (N := N) j); om
      · exact pin_mem_iff.1 hc ▸ hd
    · subst ht
      exact ((hv h hh).2 _ (hb _ ((hr.bonds _).2 ⟨h, hh, hs, rfl⟩) (by simp [bondOf]))).2 rfl

section Know
variable {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
  {F : S → Forest} {addr : V → Addr} {y : V → E2} {p : E2}

/-- §10, local: the guard of any cell is known wherever its source and cohort records sit. -/
theorem cell_guard_known (N : Net) (j : ℕ) (hj : At addr y p j)
    (hc : ∀ c ∈ N.coh j, At addr y p c) :
    Seen (records F addr) y p (fun s => N.isOpen (F s) j) := guard_known hj hc

/-- Within one loaded comparator, across reachable states, the record of the single held
child alone decides a cell's guard. -/
theorem pin_known_of_fixed {P Q : ℕ} (hF : ∀ s, Reachable P Q (F s)) {j : ℕ}
    (hj : j < (circuit P Q).K) (hat : At addr y p ((circuit P Q).pin j)) :
    Seen (records F addr) y p (fun s => (circuit P Q).isOpen (F s) j) := by
  have key : ∀ s, (circuit P Q).isOpen (F s) j = free j (recAt (F s) ((circuit P Q).pin j)) := by
    intro s
    obtain ⟨d, hr, -⟩ := (hF s).inv
    have hv := circuit_valid P Q
    exact isOpen_eq_free hv hr hj
  obtain ⟨w, hw, hy⟩ := hat
  refine seen_iff.2 fun s t he => ?_
  have := he w hy
  simp only [records, hw] at this
  simp only [key, this]

/-- After the run, the records of the first exit's fan determine the verdict. -/
theorem verdict_known_after {P Q : S → ℕ} (hF : ∀ s, Maximal (P s) (Q s) (F s))
    (h0 : At addr y p 0) (hc : ∀ s, ∀ c ∈ (circuit (P s) (Q s)).coh 0, At addr y p c) :
    Seen (records F addr) y p (fun s => verdict (P s) (Q s)) := by
  refine seen_iff.2 fun s t he => ?_
  have key : ∀ c, At addr y p c → recAt (F s) c = recAt (F t) c := by
    rintro _ ⟨w, rfl, hw⟩; exact he w hw
  have e : ∀ s, verdict (P s) (Q s) = enabled (F s) 0 ((circuit (P s) (Q s)).coh 0) := fun s => by
    rw [Bool.eq_iff_iff, verdict_iff]; exact (maximal_correct (hF s)).1.symm
  simp only [e]
  -- both receipts agree, so the cohorts agree
  have hrec : receipt (F s) 0 = receipt (F t) 0 := congrArg Rec.fan (key 0 h0)
  have rs : ∀ s, receipt (F s) 0 = some ((circuit (P s) (Q s)).coh 0) := fun s =>
    (maximal_rep (hF s)).receipt_eq (by simp only [circuit]; omega) fun h => h.2.1 rfl
  rw [rs, rs, Option.some.injEq] at hrec
  rw [← hrec]
  exact enabled_congr (key 0 h0) fun c h => key c (hc s c h)

end Know

/-! ### A fixed-address board, so that different inputs share addresses -/

/-- Rail A on a board of capacity M. -/
def bA (M P Q : ℕ) : Rail := ⟨0, P, Q, 1 + M⟩
def bB (M P Q : ℕ) : Rail := ⟨1 + 2 * M, Q + 1, P, 3 + 3 * M⟩

/-- The same wiring as circuit, with every slot at an address that depends only on M.
Unused slots are opened and carry no holds. -/
def board (M P Q : ℕ) : Net :=
  ⟨3 + 4 * M, (bA M P Q).holds ++ (bB M P Q).holds, [0, 1 + 2 * M]⟩

theorem board_valid {M P Q : ℕ} (hP : P ≤ M) (hQ : Q ≤ M) : (board M P Q).Valid := by
  intro h hh
  rcases List.mem_append.1 hh with hh | hh <;>
  · obtain ⟨a, b, c⟩ := Rail.holds_range (by simp only [bA, bB]; omega) hh
    simp only [bA, bB, Rail.size, board] at *
    exact ⟨by omega, fun o ho => ⟨by have := c o ho; omega, (c o ho).2.2⟩⟩

theorem placedBA {M P Q : ℕ} (hP : P ≤ M) (hQ : Q ≤ M) : Placed (board M P Q) (bA M P Q) where
  ord := by simp only [bA]; omega
  fits := by simp only [board, bA, Rail.size]; omega
  sub h hh := List.mem_append_left _ hh
  own h hh _ h2 := by
    rcases List.mem_append.1 hh with hh | hh
    · exact hh
    · have := (Rail.holds_range (by simp only [bB]; omega) hh).1
      simp only [bA, bB, Rail.size] at *; omega
  exit_mem := by simp [board, bA, Rail.exit]
  tok j h1 h2 := by
    simp only [board, bA, Rail.size, List.mem_cons, List.not_mem_nil, or_false] at *; omega

theorem placedBB {M P Q : ℕ} (hP : P ≤ M) (hQ : Q ≤ M) : Placed (board M P Q) (bB M P Q) where
  ord := by simp only [bB]; omega
  fits := by simp only [board, bB, Rail.size]; omega
  sub h hh := List.mem_append_right _ hh
  own h hh h1 _ := by
    rcases List.mem_append.1 hh with hh | hh
    · have := (Rail.holds_range (by simp only [bA]; omega) hh).2.1
      simp only [bA, bB, Rail.size] at *; omega
    · exact hh
  exit_mem := by simp [board, bB, Rail.exit]
  tok j h1 h2 := by
    simp only [board, bB, Rail.size, List.mem_cons, List.not_mem_nil, or_false] at *; omega

/-- A state of the board reached by token returns. -/
def BReach (M P Q : ℕ) (g : Forest) : Prop := (board M P Q).Reach (board M P Q).load g

theorem BReach.inv {M P Q : ℕ} (hP : P ≤ M) (hQ : Q ≤ M) {g : Forest} (h : BReach M P Q g) :
    ∃ done, (board M P Q).Rep done g ∧ RailInv (bA M P Q) done ∧ RailInv (bB M P Q) done := by
  have hv := board_valid hP hQ
  induction h with
  | refl => exact ⟨_, (load_spec hv).1, ⟨id, fun _ _ h => h.elim⟩, ⟨id, fun _ _ h => h.elim⟩⟩
  | tail _ hs ih =>
    obtain ⟨d, hr, a, b⟩ := ih
    obtain ⟨j, hx, ho, hr'⟩ := hr.tokStep hv hs
    exact ⟨_, hr', a.step (placedBA hP hQ) hv hr hx ho, b.step (placedBB hP hQ) hv hr hx ho⟩

def bRun (M P Q : ℕ) : Forest := (board M P Q).settle (List.range (board M P Q).K) (board M P Q).load

/-- The board computes the same verdicts as the tight circuit. -/
theorem board_correct {M P Q : ℕ} (hP : P ≤ M) (hQ : Q ≤ M) {g : Forest} (h : BReach M P Q g)
    (hq : (board M P Q).Quiescent g) :
    (board M P Q).isOpen g 0 = verdict P Q ∧ (board M P Q).isOpen g (1 + 2 * M) = !verdict P Q := by
  obtain ⟨d, hr, a, b⟩ := h.inv hP hQ
  have hv := board_valid hP hQ
  have x : (board M P Q).isOpen g 0 = true ↔ P ≤ Q := (a.final (placedBA hP hQ) hv hr hq).2.2
  have z : (board M P Q).isOpen g (1 + 2 * M) = true ↔ Q + 1 ≤ P := (b.final (placedBB hP hQ) hv hr hq).2.2
  constructor
  · rw [Bool.eq_iff_iff, x, verdict_iff]
  · rw [Bool.eq_iff_iff, z, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, verdict_iff]; omega

theorem bRun_spec {M P Q : ℕ} (hP : P ≤ M) (hQ : Q ≤ M) :
    BReach M P Q (bRun M P Q) ∧ (board M P Q).Quiescent (bRun M P Q) :=
  settle_spec (board_valid hP hQ) fun _ hj => List.mem_range.2 hj

/-- Address of the held child of cell j on a board of capacity M. -/
def bpin (M j : ℕ) : ℕ := 3 + 4 * M + 2 * j

/-- All input pairs with P, Q ≤ M. -/
abbrev Inputs (M : ℕ) := Fin (M + 1) × Fin (M + 1)

theorem Inputs.le {M : ℕ} (s : Inputs M) : s.1.val ≤ M ∧ s.2.val ≤ M :=
  ⟨Nat.lt_succ_iff.1 s.1.2, Nat.lt_succ_iff.1 s.2.2⟩

def vlab {M : ℕ} (s : Inputs M) : Bool := verdict s.1 s.2

theorem vlab_iff {M : ℕ} (s : Inputs M) : vlab s = true ↔ s.1.val ≤ s.2.val := verdict_iff _ _

section Board
variable {M : ℕ} {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
  {I : S → Inputs M} {F : S → Forest} {addr : V → Addr} {y : V → E2} {p : E2}

/-- Sufficiency at any stage: for any family of board states, loaded, mid-run or finished,
a point holding the held child of each of rail A's M left slots knows the verdict. -/
theorem verdict_known_of_left (hF : ∀ s, BReach M (I s).1 (I s).2 (F s))
    (hat : ∀ i, i < M → At addr y p (bpin M (1 + i))) :
    Seen (records F addr) y p (fun s => vlab (I s)) := by
  have key : ∀ s, vlab (I s) = true ↔ ∀ i, i < M → pinned (board M (I s).1 (I s).2) (F s) (1 + i) = false := by
    intro s
    obtain ⟨hP, hQ⟩ := (I s).le
    obtain ⟨d, hr, -⟩ := (hF s).inv hP hQ
    have e : ∀ i, i < M → (pinned (board M (I s).1 (I s).2) (F s) (1 + i) = true ↔
        (I s).2.val ≤ i ∧ i < (I s).1.val) := by
      intro i hiM
      rw [pinned_iff hr]
      simp only [board, List.mem_append, Rail.mem_holds, bA, bB, Rail.holder, Rail.left, Rail.right,
        Rail.exit, Prod.mk.injEq]
      constructor
      · rintro (⟨k, hk, ⟨e, -⟩ | ⟨e, e2⟩⟩ | ⟨k, hk, ⟨e, -⟩ | ⟨e, e2⟩⟩)
        · cases e
        · split_ifs at e with hm
          omega
        · cases e
        · split_ifs at e with hm
          omega
      · rintro ⟨a, b⟩
        exact Or.inl ⟨i, b, Or.inr ⟨by simp [show ¬ i < (I s).2.val by omega], by omega⟩⟩
    rw [vlab_iff]
    constructor
    · intro h i hi
      rw [Bool.eq_false_iff, ne_eq, e i hi]; omega
    · intro h
      by_contra hn
      have := (e (I s).2 (by omega)).2 ⟨le_rfl, by omega⟩
      rw [h _ (by omega)] at this; cases this
  refine seen_iff.2 fun s t he => ?_
  rw [Bool.eq_iff_iff, key, key]
  refine forall₂_congr fun i hi => ?_
  obtain ⟨w, hw, hy⟩ := hat i hi
  have := he w hy
  simp only [records, hw] at this
  change (recAt (F s) (bpin M (1 + i))).holds.any _ = _ ↔ (recAt (F t) (bpin M (1 + i))).holds.any _ = _
  rw [this]

/-- Sufficiency after the run: the held child of either exit alone determines the verdict. -/
theorem verdict_known_of_exit (hF : ∀ s, BReach M (I s).1 (I s).2 (F s) ∧
      (board M (I s).1 (I s).2).Quiescent (F s))
    (hat : At addr y p (bpin M 0) ∨ At addr y p (bpin M (1 + 2 * M))) :
    Seen (records F addr) y p (fun s => vlab (I s)) := by
  have key : ∀ s j, j < 3 + 4 * M →
      (board M (I s).1 (I s).2).isOpen (F s) j = free j (recAt (F s) (bpin M j)) := by
    intro s j hj
    obtain ⟨hP, hQ⟩ := (I s).le
    obtain ⟨d, hr, -⟩ := (hF s).1.inv hP hQ
    have hv := board_valid hP hQ
    set N := board M (I s).1 (I s).2
    change _ = free j (recAt (F s) (N.pin j))
    exact isOpen_eq_free hv hr hj
  have corr := fun s => board_correct (I s).le.1 (I s).le.2 (hF s).1 (hF s).2
  rcases hat with ⟨w, hw, hy⟩ | ⟨w, hw, hy⟩
  · refine seen_iff.2 fun s t he => ?_
    have := he w hy
    simp only [records, hw] at this
    simp only [vlab]
    rw [← (corr s).1, ← (corr t).1, key s 0 (by omega),
      key t 0 (by omega), this]
  · refine seen_iff.2 fun s t he => ?_
    have := he w hy
    simp only [records, hw] at this
    simp only [vlab]
    apply Bool.not_inj
    rw [← (corr s).2, ← (corr t).2, key s (1 + 2 * M) (by omega),
      key t (1 + 2 * M) (by omega), this]

end Board

/-! ### Exact characterization before the run -/

def bload {M : ℕ} (s : Inputs M) : Forest := (board M s.1 s.2).load

theorem install_nodup (B : List Bond) : ∀ f : Forest, f.bonds.Nodup →
    (exec f (B.map Move.bond)).bonds.Nodup := by
  induction B with
  | nil => intro f h; exact h
  | cons b B ih =>
    intro f h
    simp only [List.map_cons, exec]
    apply ih
    simp only [step]
    split_ifs with _ h2
    · exact h
    · exact List.nodup_cons.2 ⟨fun hm => h2 (List.any_eq_true.2 ⟨b, hm, sameBond_iff.2 ⟨rfl, fun _ => Iff.rfl⟩⟩), h⟩
    · exact h

theorem load_nodup {N : Net} : N.load.bonds.Nodup :=
  install_nodup _ _ (by rw [(openUpTo_spec (N := N) N.K le_rfl).2.1]; exact List.nodup_nil)

theorem single_of_nodup {α : Type} {L : List α} {a : α} (hnd : L.Nodup) (ha : a ∈ L)
    (h : ∀ b ∈ L, b = a) : L = [a] := by
  match L, hnd, ha with
  | [b], _, _ => rw [h b (by simp)]
  | b :: c :: _, hnd, _ =>
    exact absurd (by rw [h b (by simp), ← h c (by simp)]; simp : b ∈ c :: _) (List.nodup_cons.1 hnd).1

/-- The record at the held child of left slot i of rail A, at load time. -/
theorem bload_rec {M : ℕ} (s : Inputs M) {i : ℕ} (hi : i < M) :
    recAt (bload s) (bpin M (1 + i)) =
      ⟨true, none, if i < s.1.val then [if i < s.2.val then some (1 + M + i) else none] else []⟩ := by
  obtain ⟨hP, hQ⟩ := s.le
  have hr : (board M s.1 s.2).Rep (fun _ => False) (bload s) := (load_spec (board_valid hP hQ)).1
  have hl : bpin M (1 + i) ∈ (bload s).live :=
    (hr.live _).2 (Or.inr ⟨1 + i, by simp only [board]; omega, id, pin_mem (N := board M s.1 s.2) _⟩)
  have hrec : receipt (bload s) (bpin M (1 + i)) = none := lookup_eq_none_iff.2 fun r h e => by
    have := ((hr.fans r).1 h).1
    rw [e] at this; simp only [board, bpin] at this; om
  have hnd : (bload s).bonds.Nodup := load_nodup
  simp only [recAt, hrec, mem, hl, decide_true]
  congr 1
  set N := board M s.1 s.2 with hN
  set L := (bload s).bonds.filter fun b => decide (bpin M (1 + i) ∈ b.ends) with hL
  have memL : ∀ b, b ∈ L → ∃ k, k = i ∧ i < s.1.val ∧ b = N.bondOf ((bA M s.1 s.2).holder i, 1 + i) := by
    intro b hb
    obtain ⟨hb, hc⟩ := List.mem_filter.1 hb
    obtain ⟨h, hh, -, rfl⟩ := (hr.bonds b).1 hb
    have ht : h.2 = 1 + i := by
      simp [bondOf, Net.pin, hN, board, bpin] at hc; om
    rcases List.mem_append.1 hh with hh | hh
    · obtain ⟨k, hk, rfl | rfl⟩ := Rail.mem_holds.1 hh
      · simp [bA, Rail.exit] at ht; omega
      · have : k = i := by simp [bA, Rail.left] at ht; omega
        subst this
        exact ⟨k, rfl, hk, congrArg (fun t => N.bondOf (_, t)) ht⟩
    · have := (Rail.holds_range (by simp only [bB]; omega) hh).1
      simp only [bB] at this; omega
  have hndL : L.Nodup := hnd.filter _
  split_ifs with h1 h2
  · have hm : N.bondOf ((bA M s.1 s.2).holder i, 1 + i) ∈ L := List.mem_filter.2
      ⟨(hr.bonds _).2 ⟨_, List.mem_append_left _ (Rail.mem_holds.2 ⟨i, h1, Or.inr (by simp [bA, Rail.left])⟩),
        fun _ _ h => h, rfl⟩, by simp [bondOf, Net.pin, hN, board, bpin]⟩
    rw [single_of_nodup hndL hm fun b hb => (memL b hb).choose_spec.2.2]
    simp [bondOf, Rail.holder, Rail.right, bA, h2]
  · have hm : N.bondOf ((bA M s.1 s.2).holder i, 1 + i) ∈ L := List.mem_filter.2
      ⟨(hr.bonds _).2 ⟨_, List.mem_append_left _ (Rail.mem_holds.2 ⟨i, h1, Or.inr (by simp [bA, Rail.left])⟩),
        fun _ _ h => h, rfl⟩, by simp [bondOf, Net.pin, hN, board, bpin]⟩
    rw [single_of_nodup hndL hm fun b hb => (memL b hb).choose_spec.2.2]
    simp [bondOf, Rail.holder, bA, h2]
  · rw [List.eq_nil_iff_forall_not_mem.2 fun b hb => h1 (memL b hb).choose_spec.2.1]; rfl

def inp {M : ℕ} (P Q : ℕ) (hP : P ≤ M) (hQ : Q ≤ M) : Inputs M := (⟨P, by omega⟩, ⟨Q, by omega⟩)

def slotAddr (M : ℕ) (i : Fin M) : Addr := bpin M (1 + i)

/-- Exact characterization. Over all inputs P, Q ≤ M, observing the held children of rail A's
left slots at load time, a point knows the verdict iff every one of those records sits there. -/
theorem verdict_known_iff (M : ℕ) (y : Fin M → E2) (p : E2) :
    Seen (records (bload (M := M)) (slotAddr M)) y p vlab ↔ ∀ i, y i = p := by
  constructor
  · intro hk i
    by_contra hn
    have hi := i.2
    have := seen_iff.1 hk (inp (i.val + 1) (i.val + 1) hi hi) (inp (i.val + 1) i.val hi hi.le)
      fun w hw => by
        have hne : w.val ≠ i.val := fun e => hn (Fin.ext e ▸ hw)
        simp only [records, slotAddr, bload_rec _ w.2, inp]
        congr 1
        split_ifs <;> first | rfl | omega
    have h1 : vlab (inp (M := M) (i.val + 1) (i.val + 1) hi hi) = true := (vlab_iff _).2 le_rfl
    rw [h1] at this
    have : i.val + 1 ≤ i.val := (vlab_iff _).1 this.symm
    omega
  · intro hy
    exact verdict_known_of_left (I := id) (fun _ => Relation.ReflTransGen.refl)
      fun i hi => ⟨⟨i, hi⟩, rfl, hy _⟩

/-- Fewer records are not enough: dropping any single slot loses the verdict. -/
theorem drop_slot_not_known {M : ℕ} (k : Fin M) :
    ¬ Seen (records (bload (M := M)) (slotAddr M)) (fun i => pt (decide (i ≠ k))) (pt true) vlab :=
  fun h => pt_ne (by simpa using (verdict_known_iff M _ _).1 h k)

/-- If the slots are spread over distinct points, no point knows the verdict. -/
theorem spread_slots_not_known {M : ℕ} (hM : 2 ≤ M) {y : Fin M → E2} (hy : Function.Injective y)
    (p : E2) : ¬ Seen (records (bload (M := M)) (slotAddr M)) y p vlab := fun h => by
  have hall := (verdict_known_iff M y p).1 h
  have := hy ((hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm)
  simp at this

/-- The loaded board for (1,1) and (1,0) with capacity 1. -/
def pairLoad : Bool → Forest := pick (board 1 1 1).load (board 1 1 0).load
def pairV : Bool → Bool := pick (verdict 1 1) (verdict 1 0)

theorem pairV_ne : pairV true ≠ pairV false := by simp [pairV, pick, verdict_eq]

/-- Counterexample: before the run, every record of the first exit's fan together does not
determine the verdict. -/
theorem exit_before_not_known :
    ¬ Seen (records pairLoad (fun w : Fin 3 => [0, 7, 8].getD w 0)) (fun _ => 0) 0 pairV :=
  fun h => pairV_ne (seen_iff.1 h true false fun w _ =>
    (by decide : ∀ w : Fin 3, records pairLoad (fun w : Fin 3 => [0, 7, 8].getD w 0) w true =
      records pairLoad (fun w : Fin 3 => [0, 7, 8].getD w 0) w false) w)

/-- Counterexample: all seven source records of the board, without any child records,
do not determine the verdict. -/
theorem sources_not_known :
    ¬ Seen (records pairLoad (fun w : Fin 7 => w.val)) (fun _ => 0) 0 pairV :=
  fun h => pairV_ne (seen_iff.1 h true false fun w _ =>
    (by decide : ∀ w : Fin 7, records pairLoad (fun w : Fin 7 => w.val) w true =
      records pairLoad (fun w : Fin 7 => w.val) w false) w)

/-- Counterexample: the number of left tokens alone does not determine the verdict. -/
theorem left_count_not_known (M : ℕ) (hM : 1 ≤ M) :
    ¬ SeenBy (fun s : Inputs M => s.1.val) vlab :=
  not_seenBy (inp 1 1 hM hM) (inp 1 0 hM (Nat.zero_le _)) rfl
    (by simp [vlab, inp, verdict_eq])

/-- The verdict is coarser than the inputs: it does not determine P. -/
theorem verdict_not_knows_input :
    ¬ SeenBy (vlab (M := 1)) (fun s => s.1.val) :=
  not_seenBy (inp 0 1 (by omega) le_rfl) (inp 1 1 le_rfl le_rfl)
    (by simp [vlab, inp, verdict_eq]) (by decide)

/-- A tensor carrying only the verdict at p is a local image, in gln's sense, of the tensor
of slot records. -/
theorem verdictTensor_img (M : ℕ) (p : E2) (μ : Inputs M → ℚ) :
    (obsTensor (fun _ : Unit => vlab (M := M)) (fun _ => p) μ).Img
      (obsTensor (records bload (slotAddr M)) (fun _ => p) μ) :=
  obs_img fun _ => (verdict_known_iff M _ p).2 fun _ => rfl

/-- The same through gln's KnowsAt directly. -/
theorem verdict_knowsAt (M : ℕ) (p : E2) :
    KnowsAt (obsTensor (records (bload (M := M)) (slotAddr M)) (fun _ => p) fun _ => 1)
      (obsPattern _ _ _) p vlab :=
  (verdict_known_iff M _ p).2 fun _ => rfl

/-! ## 4. Signed lanes (an extension of this file) -/

/-- Load the two lane counts of §02 into the comparator. -/
def laneVerdict (f : Forest) (P N : Addr) : Bool := verdict (portCount f P) (portCount f N)

theorem laneVerdict_iff (f : Forest) (P N : Addr) :
    laneVerdict f P N = true ↔ signed f P N ≤ 0 := by
  rw [laneVerdict, verdict_iff, signed]; omega

/-- Two comparators, one per orientation, give the three-way sign. -/
def laneSign (f : Forest) (P N : Addr) : ℤ :=
  if !laneVerdict f P N then 1 else if !laneVerdict f N P then -1 else 0

theorem laneSign_eq (f : Forest) (P N : Addr) : laneSign f P N = (signed f P N).sign := by
  simp only [laneSign, laneVerdict, verdict_eq, signed]
  rcases lt_trichotomy (portCount f P) (portCount f N) with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]; simp [h.le, not_le.2 h]
  · simp [h]
  · rw [Int.sign_eq_one_of_pos (by omega)]; simp [not_le.2 h]

theorem fixture_laneSign : laneSign minus6 0 1 = -1 ∧ laneSign (seeds 2) 0 1 = 0 := by
  rw [laneSign_eq, laneSign_eq]; decide

/-- The records that determine the signed readout also determine the lane verdict. -/
theorem laneVerdict_known {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
    {F : S → Forest} {addr : V → Addr} {y : V → E2} {p : E2} {P N : Addr} {K : Addr → Prop}
    (hwf : ∀ s, WF (F s)) (hP : K P) (hN : K N)
    (hcl : ∀ s c, K c → ∀ D, receipt (F s) c = some D → ∀ d ∈ D, K d)
    (hat : ∀ c, K c → At addr y p c) :
    Seen (records F addr) y p (fun s => laneVerdict (F s) P N) := by
  refine seen_iff.2 fun s t he => ?_
  have := seen_iff.1 (signed_known hwf hP hN hcl hat) s t he
  rw [Bool.eq_iff_iff, laneVerdict_iff, laneVerdict_iff, this]

theorem one_lane_not_known :
    ¬ SeenBy (fun s => portCount (pick (exec (seeds 2) [D_ 0]) (exec (seeds 2) [D_ 0, D_ 1]) s) 0)
      (fun s => laneVerdict (pick (exec (seeds 2) [D_ 0]) (exec (seeds 2) [D_ 0, D_ 1]) s) 0 1) :=
  not_seenBy true false (by decide) (by simp [laneVerdict, pick, verdict_eq]; decide)

/-! ## 5. Certified bounds and the stopping loop (§09, §10, §B) -/

/-- §10: for W = a/b and tolerance c/d the loader uses P = a*d and Q = b*c. -/
def crossVerdict (a b c d : ℕ) : Bool := verdict (a * d) (b * c)

theorem crossVerdict_iff (a c : ℕ) {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    crossVerdict a b c d = true ↔ (a : ℚ) / b ≤ (c : ℚ) / d := by
  rw [crossVerdict, verdict_iff, div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd),
    mul_comm (c : ℚ)]
  norm_cast

/-- The same test on reduced nonnegative fractions. -/
def ratVerdict (w tol : ℚ) : Bool := crossVerdict w.num.toNat w.den tol.num.toNat tol.den

theorem rat_eq_div {w : ℚ} (hw : 0 ≤ w) : w = (w.num.toNat : ℚ) / w.den := by
  conv_lhs => rw [← Rat.num_div_den w]
  congr 1
  have := Rat.num_nonneg.2 hw
  exact_mod_cast (Int.toNat_of_nonneg this).symm

theorem ratVerdict_iff {w tol : ℚ} (hw : 0 ≤ w) (ht : 0 ≤ tol) :
    ratVerdict w tol = true ↔ w ≤ tol := by
  rw [ratVerdict, crossVerdict_iff _ _ w.den_pos tol.den_pos, ← rat_eq_div hw, ← rat_eq_div ht]

/-- The pair loaded by ratVerdict. -/
def ratLoad (w tol : ℚ) : ℕ × ℕ := (w.num.toNat * tol.den, w.den * tol.num.toNat)

theorem ratVerdict_eq_load (w tol : ℚ) : ratVerdict w tol = verdict (ratLoad w tol).1 (ratLoad w tol).2 := rfl

/-- The recurrence t₀ = 1, t_{j+1} = u t_j/(j+1). -/
def term (u : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => u * term u j / (j + 1)

/-- S₀ = 1, S_{n+1} = S_n + t_{n+1}. -/
def partialSum (u : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => partialSum u n + term u (n + 1)

/-- W_n = t_{n+1}/(1 − u/(n+2)). -/
def width (u : ℚ) (n : ℕ) : ℚ := term u (n + 1) / (1 - u / (n + 2))

theorem term_eq (u : ℚ) (j : ℕ) : term u j = u ^ j / j.factorial := by
  induction j with
  | zero => simp [term]
  | succ j ih =>
    rw [term, ih, Nat.factorial_succ, pow_succ]; push_cast; rw [mul_div_assoc', div_div, mul_comm u, mul_comm ((j:ℚ)+1)]

theorem partialSum_eq (u : ℚ) (n : ℕ) :
    partialSum u n = ∑ j ∈ Finset.range (n + 1), u ^ j / j.factorial := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum, ih, term_eq, Finset.sum_range_succ _ (n + 1)]

theorem width_closed (u : ℚ) (n : ℕ) :
    width u n = term u n * u / ((n + 1) * (1 - u / (n + 2))) := by
  rw [width, term, div_div, mul_comm u]

theorem term_nonneg {u : ℚ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ term u j := by
  rw [term_eq]; positivity

theorem denom_pos {u : ℚ} (hu : u ≤ 1) (n : ℕ) : 0 < 1 - u / (n + 2) := by
  rw [sub_pos, div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℚ) ≤ n)]

theorem width_nonneg {u : ℚ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) : 0 ≤ width u n :=
  div_nonneg (term_nonneg h0 _) (denom_pos h1 n).le

/-- The geometric majorant on the omitted terms. -/
theorem tail_majorant {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n k : ℕ) :
    ∑ i ∈ Finset.range k, x ^ (n + 1 + i) / (n + 1 + i).factorial ≤
      x ^ (n + 1) / (n + 1).factorial * ∑ i ∈ Finset.range k, (x / (n + 2)) ^ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  clear ‹i ∈ _›
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show n + 1 + (i + 1) = (n + 1 + i) + 1 by omega, Nat.factorial_succ, pow_succ, pow_succ]
    have hle : (n : ℝ) + 2 ≤ ((n + 1 + i + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    calc x ^ (n + 1 + i) * x / (((n + 1 + i + 1) * (n + 1 + i).factorial : ℕ) : ℝ)
        = (x ^ (n + 1 + i) / (n + 1 + i).factorial) * (x / ((n + 1 + i + 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_mul, div_mul_div_comm, mul_comm ((n + 1 + i).factorial : ℝ)]
      _ ≤ (x ^ (n + 1) / (n + 1).factorial * (x / (n + 2)) ^ i) * (x / (n + 2)) :=
          mul_le_mul ih (div_le_div_of_nonneg_left h0 (by positivity) hle) (by positivity) (by positivity)
      _ = _ := by ring

/-- §09, §B: for rational 0 ≤ u ≤ 1, 0 ≤ e^u − S_n ≤ W_n. -/
theorem exp_enclosure {u : ℚ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) :
    0 ≤ Real.exp u - partialSum u n ∧ Real.exp u - partialSum u n ≤ width u n := by
  have x0 : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have x1 : (u : ℝ) ≤ 1 := by exact_mod_cast h1
  have hS : ((partialSum u n : ℚ) : ℝ) = ∑ j ∈ Finset.range (n + 1), (u : ℝ) ^ j / j.factorial := by
    rw [partialSum_eq]; push_cast; rfl
  have hW : ((width u n : ℚ) : ℝ) = (u : ℝ) ^ (n + 1) / (n + 1).factorial / (1 - u / (n + 2)) := by
    rw [width, term_eq]; push_cast; rfl
  rw [hS, hW]
  refine ⟨sub_nonneg.2 (Real.sum_le_exp_of_nonneg x0 _), ?_⟩
  have hr0 : (0 : ℝ) ≤ u / (n + 2) := by positivity
  have hr1 : (u : ℝ) / (n + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have bound : ∀ k, ∑ j ∈ Finset.range (n + 1 + k), (u : ℝ) ^ j / j.factorial ≤
      ∑ j ∈ Finset.range (n + 1), (u : ℝ) ^ j / j.factorial +
        (u : ℝ) ^ (n + 1) / (n + 1).factorial / (1 - u / (n + 2)) := by
    intro k
    rw [Finset.sum_range_add]
    gcongr
    refine (tail_majorant x0 x1 n k).trans ?_
    rw [div_eq_mul_inv _ (1 - _)]
    gcongr
    rw [← one_div, le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg hr0 k]
  have hsum : HasSum (fun j : ℕ => (u : ℝ) ^ j / j.factorial) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  rw [sub_le_iff_le_add']
  refine le_of_tendsto' hsum.tendsto_sum_nat fun m => ?_
  refine le_trans ?_ (bound m)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => by positivity

/-- §09: 0 ≤ e − S_n ≤ W_n. -/
theorem e_enclosure (n : ℕ) :
    0 ≤ Real.exp 1 - partialSum 1 n ∧ Real.exp 1 - partialSum 1 n ≤ width 1 n := by
  simpa using exp_enclosure (u := 1) zero_le_one le_rfl n

theorem width_one (n : ℕ) : width 1 n = (n + 2) / ((n + 1).factorial * (n + 1)) := by
  rw [width, term_eq]
  have : (1 : ℚ) - 1 / (n + 2) = (n + 1) / (n + 2) := by field_simp; ring
  rw [this]; field_simp; ring

theorem width_one_le (n : ℕ) : width 1 n ≤ 3 / (n + 1) := by
  rw [width_one]
  have hf : (1 : ℚ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have : (0:ℚ) ≤ n := Nat.cast_nonneg n
  have hfac : (n : ℚ) + 1 ≤ (n + 1).factorial := by exact_mod_cast Nat.self_le_factorial (n + 1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hfac (show (0:ℚ) ≤ n + 1 by positivity)]

theorem exists_stop {tol : ℚ} (ht : 0 < tol) : ∃ n, ratVerdict (width 1 n) tol = true := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / tol)
  refine ⟨n, (ratVerdict_iff (width_nonneg zero_le_one le_rfl n) ht.le).2 ?_⟩
  refine (width_one_le n).trans ?_
  rw [div_lt_iff₀ ht] at hn
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-- The first degree at which the comparator's first exit opens. -/
def stopDegree {tol : ℚ} (ht : 0 < tol) : ℕ := Nat.find (exists_stop ht)

/-- The interval [S_n, S_n + W_n] emitted at that degree. -/
def emit {tol : ℚ} (ht : 0 < tol) : ℚ × ℚ :=
  (partialSum 1 (stopDegree ht), partialSum 1 (stopDegree ht) + width 1 (stopDegree ht))

theorem stop_iff {tol : ℚ} (ht : 0 < tol) (n : ℕ) : ratVerdict (width 1 n) tol = true ↔ width 1 n ≤ tol :=
  ratVerdict_iff (width_nonneg zero_le_one le_rfl n) ht.le

theorem stopDegree_eq {tol : ℚ} (ht : 0 < tol) {n : ℕ} (h : width 1 n ≤ tol)
    (hlt : ∀ m < n, tol < width 1 m) : stopDegree ht = n :=
  (Nat.find_eq_iff _).2 ⟨(stop_iff ht n).2 h, fun m hm hs => not_le.2 (hlt m hm) ((stop_iff ht m).1 hs)⟩

/-- Before stopping, the second exit is the one that opens. -/
theorem continue_before_stop {tol : ℚ} (ht : 0 < tol) {m : ℕ} (hm : m < stopDegree ht) :
    exitB ((width 1 m).num.toNat * tol.den) ((width 1 m).den * tol.num.toNat)
      (runCmp ((width 1 m).num.toNat * tol.den) ((width 1 m).den * tol.num.toNat)) = true := by
  have := Nat.find_min (exists_stop ht) hm
  rw [runCmp_exitB, decide_eq_true_eq]
  simp only [ratVerdict, crossVerdict, verdict_iff] at this
  omega

/-- The loop is sound: the emitted interval contains e and its width is at most the tolerance. -/
theorem emit_certified {tol : ℚ} (ht : 0 < tol) :
    ((emit ht).1 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ (emit ht).2 ∧ (emit ht).2 - (emit ht).1 ≤ tol := by
  obtain ⟨a, b⟩ := e_enclosure (stopDegree ht)
  have c : width 1 (stopDegree ht) ≤ tol := (stop_iff ht _).1 (Nat.find_spec (exists_stop ht))
  simp only [emit]
  push_cast
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The worked values of §09 and §10 -/

theorem fixture_degree_two :
    term 1 1 = 1 ∧ term 1 2 = 1/2 ∧ term 1 3 = 1/6 ∧ partialSum 1 2 = 5/2 ∧ width 1 2 = 2/9 ∧
      partialSum 1 2 + width 1 2 = 49/18 ∧ (4/18 : ℚ) = width 1 2 ∧ (98/36 : ℚ) = 49/18 := by
  norm_num [term, partialSum, width]

theorem fixture_stop_quarter :
    stopDegree (tol := 1/4) (by norm_num) = 2 ∧ width 1 2 = 2/9 ∧
      ratLoad (width 1 2) (1/4) = (8, 9) ∧ crossVerdict 2 9 1 4 = true := by
  have hw : width 1 2 = 2/9 := by norm_num [width, term]
  refine ⟨stopDegree_eq _ (by norm_num [width, term]) fun m hm => ?_, hw, by rw [hw]; decide +kernel,
    (verdict_iff 8 9).2 (by norm_num)⟩
  interval_cases m <;> norm_num [width, term]

theorem fixture_stop_tie :
    stopDegree (tol := 2/9) (by norm_num) = 2 ∧
      ratLoad (width 1 2) (2/9) = (18, 18) ∧ verdict 18 18 = true := by
  have hw : width 1 2 = 2/9 := by norm_num [width, term]
  refine ⟨stopDegree_eq _ (by norm_num [width, term]) fun m hm => ?_, by rw [hw]; decide +kernel,
    (verdict_iff 18 18).2 le_rfl⟩
  interval_cases m <;> norm_num [width, term]

theorem fixture_stop_sixteenth :
    stopDegree (tol := 1/16) (by norm_num) = 3 ∧ width 1 3 = 5/96 ∧
      ratLoad (width 1 3) (1/16) = (80, 96) ∧ verdict 80 96 = true := by
  have hw : width 1 3 = 5/96 := by norm_num [width, term]
  refine ⟨stopDegree_eq _ (by norm_num [width, term]) fun m hm => ?_, hw, by rw [hw]; decide +kernel,
    (verdict_iff 80 96).2 (by norm_num)⟩
  interval_cases m <;> norm_num [width, term]

/-- Small runs evaluated directly by the kernel. -/
theorem fixture_eval : exitA 2 1 (runCmp 2 1) = false ∧ exitB 2 1 (runCmp 2 1) = true ∧
    returned 1 1 (dispatch 1 1 (runCmp 1 1)) = some 0 := by decide

/-! ### §A.3: which width the stop test reads -/

/-- Reading ⌈w/ε⌉ ≤ 1 decides w ≤ ε. (The cap and the threshold 1 are this file's reading.) -/
theorem ceil_encoding_iff {w ε : ℚ} (hε : 0 < ε) (cap : ℕ) (hcap : 2 ≤ cap) :
    verdict (min cap ⌈w / ε⌉₊) 1 = true ↔ w ≤ ε := by
  rw [verdict_iff, min_le_iff, Nat.ceil_le, Nat.cast_one, div_le_one hε]
  simp [show ¬ cap ≤ 1 by omega]

/-- §A.3: passing the test on the incoming width does not bound the width of an outwardly
rounded box. The incoming interval here is illustrative; the delivered box is the paper's. -/
theorem rounded_box_wider :
    let lo : ℚ := 159/32; let hi : ℚ := 161/32
    ratVerdict (hi - lo) (1/16) = true ∧
    ((⌊lo * 16⌋ : ℚ) / 16, (⌈hi * 16⌉ : ℚ) / 16) = (79/16, 81/16) ∧
    (79/16 : ℚ) ≤ 5 ∧ (5 : ℚ) ≤ 81/16 ∧ (81/16 - 79/16 : ℚ) = 1/8 ∧
    ratVerdict (81/16 - 79/16) (1/16) = false := by
  refine ⟨(ratVerdict_iff (by norm_num) (by norm_num)).2 (by norm_num), by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, ratVerdict_iff (by norm_num) (by norm_num)]; norm_num

end ComparatorModel

#print axioms ComparatorModel.Net.mem_coh
#print axioms ComparatorModel.Net.pin_mem
#print axioms ComparatorModel.Net.pin_mem_iff
#print axioms ComparatorModel.Net.coh_inj
#print axioms ComparatorModel.Net.le_of_mem_coh
#print axioms ComparatorModel.Net.Rep.receipt_eq
#print axioms ComparatorModel.Net.Rep.isOpen_iff
#print axioms ComparatorModel.Net.Rep.close
#print axioms ComparatorModel.Net.Rep.congr
#print axioms ComparatorModel.Net.step_ret
#print axioms ComparatorModel.Net.Rep.tokStep
#print axioms ComparatorModel.Net.Rep.reach
#print axioms ComparatorModel.Net.pickTok_some
#print axioms ComparatorModel.Net.pickTok_none
#print axioms ComparatorModel.Net.length_fans_closeAt
#print axioms ComparatorModel.Net.settleAux_spec
#print axioms ComparatorModel.Net.openUpTo_wf
#print axioms ComparatorModel.Net.openUpTo_spec
#print axioms ComparatorModel.Net.install
#print axioms ComparatorModel.Net.exec_append
#print axioms ComparatorModel.Net.legal_append
#print axioms ComparatorModel.Net.openUpTo_legal
#print axioms ComparatorModel.Net.load_spec
#print axioms ComparatorModel.Net.wf_load
#print axioms ComparatorModel.Net.settle_spec
#print axioms ComparatorModel.Rail.mem_holds
#print axioms ComparatorModel.Rail.holds_range
#print axioms ComparatorModel.circuit_valid
#print axioms ComparatorModel.placedA
#print axioms ComparatorModel.placedB
#print axioms ComparatorModel.Placed.right_open
#print axioms ComparatorModel.Placed.left_open
#print axioms ComparatorModel.Placed.exit_open
#print axioms ComparatorModel.RailInv.step
#print axioms ComparatorModel.RailInv.final
#print axioms ComparatorModel.load_legal
#print axioms ComparatorModel.Reachable.inv
#print axioms ComparatorModel.reachable_sound
#print axioms ComparatorModel.reachable_never_both
#print axioms ComparatorModel.maximal_correct
#print axioms ComparatorModel.maximal_exclusive
#print axioms ComparatorModel.maximal_rep
#print axioms ComparatorModel.maximal_confluent
#print axioms ComparatorModel.reachable_extends
#print axioms ComparatorModel.settle_maximal
#print axioms ComparatorModel.runCmp_maximal
#print axioms ComparatorModel.verdict_iff
#print axioms ComparatorModel.verdict_eq
#print axioms ComparatorModel.runCmp_exitB
#print axioms ComparatorModel.sweep_orders_agree
#print axioms ComparatorModel.dispatch_spec
#print axioms ComparatorModel.delete_bonds_opens_both
#print axioms ComparatorModel.load_exitA
#print axioms ComparatorModel.release_step
#print axioms ComparatorModel.pinned_iff
#print axioms ComparatorModel.forecast_iff
#print axioms ComparatorModel.forecast_eq_verdict
#print axioms ComparatorModel.isOpen_eq_free
#print axioms ComparatorModel.cell_guard_known
#print axioms ComparatorModel.pin_known_of_fixed
#print axioms ComparatorModel.verdict_known_after
#print axioms ComparatorModel.board_valid
#print axioms ComparatorModel.placedBA
#print axioms ComparatorModel.placedBB
#print axioms ComparatorModel.BReach.inv
#print axioms ComparatorModel.board_correct
#print axioms ComparatorModel.bRun_spec
#print axioms ComparatorModel.Inputs.le
#print axioms ComparatorModel.vlab_iff
#print axioms ComparatorModel.verdict_known_of_left
#print axioms ComparatorModel.verdict_known_of_exit
#print axioms ComparatorModel.install_nodup
#print axioms ComparatorModel.load_nodup
#print axioms ComparatorModel.single_of_nodup
#print axioms ComparatorModel.bload_rec
#print axioms ComparatorModel.verdict_known_iff
#print axioms ComparatorModel.drop_slot_not_known
#print axioms ComparatorModel.spread_slots_not_known
#print axioms ComparatorModel.pairV_ne
#print axioms ComparatorModel.exit_before_not_known
#print axioms ComparatorModel.sources_not_known
#print axioms ComparatorModel.left_count_not_known
#print axioms ComparatorModel.verdict_not_knows_input
#print axioms ComparatorModel.verdictTensor_img
#print axioms ComparatorModel.verdict_knowsAt
#print axioms ComparatorModel.laneVerdict_iff
#print axioms ComparatorModel.laneSign_eq
#print axioms ComparatorModel.fixture_laneSign
#print axioms ComparatorModel.laneVerdict_known
#print axioms ComparatorModel.one_lane_not_known
#print axioms ComparatorModel.crossVerdict_iff
#print axioms ComparatorModel.rat_eq_div
#print axioms ComparatorModel.ratVerdict_iff
#print axioms ComparatorModel.ratVerdict_eq_load
#print axioms ComparatorModel.term_eq
#print axioms ComparatorModel.partialSum_eq
#print axioms ComparatorModel.width_closed
#print axioms ComparatorModel.term_nonneg
#print axioms ComparatorModel.denom_pos
#print axioms ComparatorModel.width_nonneg
#print axioms ComparatorModel.tail_majorant
#print axioms ComparatorModel.exp_enclosure
#print axioms ComparatorModel.e_enclosure
#print axioms ComparatorModel.width_one
#print axioms ComparatorModel.width_one_le
#print axioms ComparatorModel.exists_stop
#print axioms ComparatorModel.stop_iff
#print axioms ComparatorModel.stopDegree_eq
#print axioms ComparatorModel.continue_before_stop
#print axioms ComparatorModel.emit_certified
#print axioms ComparatorModel.fixture_degree_two
#print axioms ComparatorModel.fixture_stop_quarter
#print axioms ComparatorModel.fixture_stop_tie
#print axioms ComparatorModel.fixture_stop_sixteenth
#print axioms ComparatorModel.fixture_eval
#print axioms ComparatorModel.ceil_encoding_iff
#print axioms ComparatorModel.rounded_box_wider
