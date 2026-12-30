import ModelOfMath
import AssumedProduct

/-!
# Preregistration 001: tests on the live graph (N01, N02, N03, N05, N10)

Criteria are those of model-of-math/preregistration-001.md. The live-graph model is
FanForestKnowsAt.lean. Encodings chosen for these tests (Grok Bot's) are stated in each
section. Outcomes are judged in model-of-math/preregistration-001-results.md.
-/

set_option autoImplicit false

namespace Prereg001Graph

open FanForestKnowsAt ModelOfMath
open ShortestRouteBridge (Split Word)
open AssumedProduct (Plan)

/-! ## Shared: the state key (L, F, B) as a value -/

/-- The state key of §A.1 as a value: sets of live occurrences, receipts and bonds.
The allocator and list order are dropped. -/
def stateKey (f : Forest) :
    Set Addr × (Addr → Option (Set Addr)) × Set (Option Addr × Set Addr) :=
  ({c | c ∈ f.live}, fun v => (receipt f v).map fun D => {c | c ∈ D},
    {k | ∃ b ∈ f.bonds, k = (b.owner, {c | c ∈ b.ends})})

/-! ## N01. Donor receipts and KnowsAt

Encoding. A donor plan is an ordered D/T tree (AssumedProduct.Plan). A donor is produced by
executing that plan with D/T splits at the seed. receiptShape is the tree of stored receipts
below the root, keeping addresses; donorPlan is the plan that was executed; valueReadout is
the leaf count. -/

/-- Execute a plan at the live address v, children in order. -/
def build : Plan → Forest → Addr → Forest
  | .unit, f, _ => f
  | .two a b, f, v => build b (build a (splitAt f .D v) f.next) (f.next + 1)
  | .three a b c, f, v =>
    build c (build b (build a (splitAt f .T v) f.next) (f.next + 1)) (f.next + 2)

/-- A stored receipt tree: each node keeps its address and the subtrees of its cohort. -/
inductive RTree where
  | node (v : Addr) (kids : List RTree)

/-- Read the receipt tree below v from the stored receipts. -/
def readTree (f : Forest) : ℕ → Addr → RTree
  | 0, v => .node v []
  | n + 1, v => match receipt f v with
    | none => .node v []
    | some D => .node v (D.map fun c => readTree f n c)

/-- Extract a plan from a receipt tree, dropping addresses. -/
def extract : RTree → Plan
  | .node _ [a, b] => .two (extract a) (extract b)
  | .node _ [a, b, c] => .three (extract a) (extract b) (extract c)
  | .node _ _ => .unit


macro "aomega" : tactic => `(tactic| ((try dsimp only [Addr, splitAt, arity] at *); omega))


/-- The receipts stored in g below v spell out the plan p. -/
inductive Stored (g : Forest) : Addr → Plan → Prop
  | unit {v : Addr} : receipt g v = none → Stored g v .unit
  | two {v x y : Addr} {a b : Plan} : receipt g v = some [x, y] → Stored g x a → Stored g y b →
      Stored g v (.two a b)
  | three {v x y z : Addr} {a b c : Plan} : receipt g v = some [x, y, z] → Stored g x a →
      Stored g y b → Stored g z c → Stored g v (.three a b c)

theorem Stored.extract_eq {g : Forest} {v : Addr} {p : Plan} (h : Stored g v p) :
    ∀ n, p.events < n → extract (readTree g n v) = p := by
  induction h with
  | unit hr => intro n hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by aomega⟩; simp [readTree, hr, extract]
  | two hr _ _ iha ihb =>
    intro n hn; simp only [Plan.events] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by aomega⟩
    simp only [readTree, hr, List.map_cons, List.map_nil, extract, iha n (by aomega), ihb n (by aomega)]
  | three hr _ _ _ iha ihb ihc =>
    intro n hn; simp only [Plan.events] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by aomega⟩
    simp only [readTree, hr, List.map_cons, List.map_nil, extract, iha n (by aomega), ihb n (by aomega), ihc n (by aomega)]

/-- From f to g, receipts at addresses below f.next other than v are unchanged. -/
def Frame (f g : Forest) (v : Addr) : Prop := ∀ u, u < f.next → u ≠ v → receipt g u = receipt f u

/-- All addresses of a stored tree lie in a region S. -/
inductive StoredIn (S : Addr → Prop) (g : Forest) : Addr → Plan → Prop
  | unit {v : Addr} : S v → receipt g v = none → StoredIn S g v .unit
  | two {v x y : Addr} {a b : Plan} : S v → receipt g v = some [x, y] → StoredIn S g x a →
      StoredIn S g y b → StoredIn S g v (.two a b)
  | three {v x y z : Addr} {a b c : Plan} : S v → receipt g v = some [x, y, z] →
      StoredIn S g x a → StoredIn S g y b → StoredIn S g z c → StoredIn S g v (.three a b c)

theorem StoredIn.toStored {S : Addr → Prop} {g : Forest} {v : Addr} {p : Plan}
    (h : StoredIn S g v p) : Stored g v p := by
  induction h with
  | unit _ hr => exact .unit hr
  | two _ hr _ _ a b => exact .two hr a b
  | three _ hr _ _ _ a b c => exact .three hr a b c

theorem StoredIn.transfer {S T : Addr → Prop} {g k : Forest} {v : Addr} {p : Plan}
    (h : StoredIn S g v p) (hT : ∀ u, S u → T u) (hk : ∀ u, S u → receipt k u = receipt g u) :
    StoredIn T k v p := by
  induction h with
  | unit hs hr => exact .unit (hT _ hs) ((hk _ hs).trans hr)
  | two hs hr _ _ a b => exact .two (hT _ hs) ((hk _ hs).trans hr) a b
  | three hs hr _ _ _ a b c => exact .three (hT _ hs) ((hk _ hs).trans hr) a b c

theorem receipt_none_of_live {f : Forest} (h : WF f) {v : Addr} (hv : v ∈ f.live) :
    receipt f v = none :=
  lookup_eq_none_iff.2 fun r hr e => h.src_closed r hr (e ▸ hv)

theorem receipt_splitAt (f : Forest) (s : Split) (v u : Addr) :
    receipt (splitAt f s v) u = if v = u then some (fresh f.next (arity s)) else receipt f u := rfl

theorem live_splitAt (f : Forest) (s : Split) {v c : Addr} (hc : c ∈ f.live) (hne : c ≠ v) :
    c ∈ (splitAt f s v).live :=
  List.mem_append_left _ ((List.mem_erase_of_ne hne).2 hc)

theorem live_splitAt_new (f : Forest) (s : Split) (v : Addr) {i : ℕ} (hi : i < arity s) :
    f.next + i ∈ (splitAt f s v).live :=
  List.mem_append_right _ (mem_fresh.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩)

/-- One stage: after building q at w in g, the result k. -/
structure Stage (q : Plan) (g k : Forest) (w : Addr) : Prop where
  wf : WF k
  next : g.next ≤ k.next
  frame : Frame g k w
  live : ∀ c ∈ g.live, c ≠ w → c ∈ k.live
  stored : StoredIn (fun u => u = w ∨ (g.next ≤ u ∧ u < k.next)) k w q

theorem stage_two {a b : Plan} {f g1 g2 : Forest} {v : Addr} (h : WF f) (hv : v ∈ f.live)
    (A : Stage a (splitAt f .D v) g1 f.next) (B : Stage b g1 g2 (f.next + 1)) :
    Stage (.two a b) f g2 v := by
  have hvn : (v : ℕ) < f.next := h.live_lt v hv
  have n0 : (splitAt f .D v).next = f.next + 2 := rfl
  have n1 : f.next + 2 ≤ g1.next := A.next
  have n2 : g1.next ≤ g2.next := B.next
  have fr : ∀ u, u < f.next → receipt g2 u = receipt (splitAt f .D v) u := fun u hu =>
    (B.frame u (by aomega) (by aomega)).trans (A.frame u (show u < f.next + 2 by aomega) (by aomega))
  refine ⟨B.wf, by aomega, fun u hu hne => ?_, fun c hc hne => ?_, .two (Or.inl rfl) ?_
    (A.stored.transfer (fun u hu => Or.inr (by aomega)) fun u hu => B.frame u (by aomega) (by aomega))
    (B.stored.transfer (fun u hu => Or.inr (by aomega)) fun _ _ => rfl)⟩
  · rw [fr u hu, receipt_splitAt, ite_eq_right (Ne.symm hne)]
  · have hcn : (c : ℕ) < f.next := h.live_lt c hc
    exact B.live c (A.live c (live_splitAt f .D hc hne) (by aomega)) (by aomega)
  · rw [fr v hvn, receipt_splitAt, ite_eq_left rfl]; rfl

theorem stage_three {a b c : Plan} {f g1 g2 g3 : Forest} {v : Addr} (h : WF f) (hv : v ∈ f.live)
    (A : Stage a (splitAt f .T v) g1 f.next) (B : Stage b g1 g2 (f.next + 1))
    (C : Stage c g2 g3 (f.next + 2)) : Stage (.three a b c) f g3 v := by
  have hvn : (v : ℕ) < f.next := h.live_lt v hv
  have n0 : (splitAt f .T v).next = f.next + 3 := rfl
  have n1 : f.next + 3 ≤ g1.next := A.next
  have n2 : g1.next ≤ g2.next := B.next
  have n3 : g2.next ≤ g3.next := C.next
  have fr : ∀ u, u < f.next → receipt g3 u = receipt (splitAt f .T v) u := fun u hu =>
    (C.frame u (by aomega) (by aomega)).trans
      ((B.frame u (by aomega) (by aomega)).trans (A.frame u (show u < f.next + 3 by aomega) (by aomega)))
  refine ⟨C.wf, by aomega, fun u hu hne => ?_, fun d hd hne => ?_, .three (Or.inl rfl) ?_
    (A.stored.transfer (fun u hu => Or.inr (by aomega)) fun u hu =>
      (C.frame u (by aomega) (by aomega)).trans (B.frame u (by aomega) (by aomega)))
    (B.stored.transfer (fun u hu => Or.inr (by aomega)) fun u hu => C.frame u (by aomega) (by aomega))
    (C.stored.transfer (fun u hu => Or.inr (by aomega)) fun _ _ => rfl)⟩
  · rw [fr u hu, receipt_splitAt, ite_eq_right (Ne.symm hne)]
  · have hcn : (d : ℕ) < f.next := h.live_lt d hd
    exact C.live d (B.live d (A.live d (live_splitAt f .T hd hne) (by aomega)) (by aomega)) (by aomega)
  · rw [fr v hvn, receipt_splitAt, ite_eq_left rfl]; rfl

theorem built (p : Plan) : ∀ (f : Forest) (v : Addr), WF f → v ∈ f.live →
    Stage p f (build p f v) v := by
  induction p with
  | unit =>
    intro f v h hv
    exact ⟨h, le_rfl, fun _ _ _ => rfl, fun _ hc _ => hc, .unit (Or.inl rfl) (receipt_none_of_live h hv)⟩
  | two a b iha ihb =>
    intro f v h hv
    have A := iha _ f.next (wf_splitAt h .D hv) (live_splitAt_new f .D v (i := 0) (by decide))
    exact stage_two h hv A (ihb _ _ A.wf (A.live _ (live_splitAt_new f .D v (i := 1) (by decide)) (by aomega)))
  | three a b c iha ihb ihc =>
    intro f v h hv
    have A := iha _ f.next (wf_splitAt h .T hv) (live_splitAt_new f .T v (i := 0) (by decide))
    have B := ihb _ _ A.wf (A.live _ (live_splitAt_new f .T v (i := 1) (by decide)) (by aomega))
    exact stage_three h hv A B (ihc _ _ B.wf
      (B.live _ (A.live _ (live_splitAt_new f .T v (i := 2) (by decide)) (by aomega)) (by aomega)))

theorem length_fans_build (p : Plan) : ∀ f v, (build p f v).fans.length = f.fans.length + p.events := by
  induction p with
  | unit => intro f v; rfl
  | two a b iha ihb =>
    intro f v; simp only [build, iha, ihb, Plan.events]; simp [splitAt]; omega
  | three a b c iha ihb ihc =>
    intro f v; simp only [build, iha, ihb, ihc, Plan.events]; simp [splitAt]; omega

/-- The donor forest obtained by executing p at the seed. -/
def donor (p : Plan) : Forest := build p (seeds 1) 0

/-- The receipt tree read from a forest alone. -/
def shapeOf (f : Forest) (v : Addr) : RTree := readTree f (f.fans.length + 1) v

def receiptShape (p : Plan) : RTree := shapeOf (donor p) 0
def donorPlan (p : Plan) : Plan := p
def valueReadout (p : Plan) : ℕ := count (donor p)

theorem extract_receiptShape (p : Plan) : extract (receiptShape p) = donorPlan p :=
  (built p (seeds 1) 0 (wf_seeds 1) (by decide)).stored.toStored.extract_eq _ (by
    rw [donor, length_fans_build]; omega)

/-- A second three-leaf plan. -/
def planDD : Plan := .two (.two .unit .unit) .unit

/-- The witness for (b): equal leaf counts, different plans. -/
theorem n01_witness : valueReadout Plan.ter = 3 ∧ valueReadout planDD = 3 ∧
    donorPlan Plan.ter ≠ donorPlan planDD := by decide

/-- N01 bridge criterion, over every D/T donor plan. -/
theorem n01_bridge : KnownFrom receiptShape donorPlan ∧ ¬ KnownFrom valueReadout donorPlan := by
  refine ⟨fun x y h => ?_, fun h => ?_⟩
  · rw [← extract_receiptShape x, ← extract_receiptShape y, h]
  · exact n01_witness.2.2 (h _ _ (n01_witness.1.trans n01_witness.2.1.symm))

/-! ## N02. Bare move-kind words and addressed runs

Encoding. A menu is a finite list of addressed moves. A run is legal when every move is on
the menu and accepted. The declared menu is patterned on §A.5: operand 0 has been split,
owner 1 holds one of its children, and the menu offers D and R on the two owners 1 and 2. -/

def OnMenu (menu : List Move) (f : Forest) (r : List Move) : Prop :=
  (∀ m ∈ r, m ∈ menu) ∧ legal f r = true

abbrev Run (menu : List Move) (f : Forest) := {r : List Move // OnMenu menu f r}

def bareWord {menu : List Move} {f : Forest} (r : Run menu f) := r.1.map Move.kind
def endpointState {menu : List Move} {f : Forest} (r : Run menu f) := stateKey (exec f r.1)

def start2 : Forest := exec (seeds 3) [D_ 0, B_ 1 [3]]
def menu2 : List Move := [D_ 1, D_ 2, R_ 1 [5, 6], R_ 2 [5, 6]]
def runFree : List Move := [D_ 1, R_ 1 [5, 6]]
def runHeld : List Move := [D_ 2, R_ 2 [5, 6]]

theorem stateKey_ne_of_bonds {f g : Forest} (hf : f.bonds = []) {b : Bond} (hg : b ∈ g.bonds) :
    stateKey f ≠ stateKey g := by
  intro h
  have hm : ((b.owner, {c | c ∈ b.ends}) : Option Addr × Set Addr) ∈ (stateKey g).2.2 := ⟨b, hg, rfl⟩
  rw [← h] at hm
  obtain ⟨b', hb', -⟩ := hm
  simp [hf] at hb'

theorem n02_witness : (exec start2 runFree).bonds = [] ∧ (exec start2 runHeld).bonds = [⟨some 1, [3]⟩] := by
  decide

theorem n02_differ : stateKey (exec start2 runFree) ≠ stateKey (exec start2 runHeld) :=
  stateKey_ne_of_bonds (b := ⟨some 1, [3]⟩) n02_witness.1 (by rw [n02_witness.2]; simp)

/-- N02 analogy criterion: the bare word DR has two legal runs; one releases the hold and
one leaves it in place. -/
theorem n02_analogy : ∃ (f : Forest) (r r' : List Move), legal f r = true ∧ legal f r' = true ∧
    r.map Move.kind = r'.map Move.kind ∧ stateKey (exec f r) ≠ stateKey (exec f r') :=
  ⟨start2, runFree, runHeld, by decide, by decide, rfl, n02_differ⟩

/-- The same witness inside the declared menu. -/
theorem n02_not_known_menu2 : ¬ KnownFrom (bareWord (menu := menu2) (f := start2)) endpointState :=
  fun h => n02_differ (h ⟨runFree, by simp [OnMenu, menu2, runFree]; decide⟩
    ⟨runHeld, by simp [OnMenu, menu2, runHeld]; decide⟩ rfl)

/-- Read universally over declared menus and starts, the bridge criterion fails. -/
theorem n02_not_bridge_all :
    ¬ ∀ (menu : List Move) (f : Forest), KnownFrom (bareWord (menu := menu) (f := f)) endpointState :=
  fun h => n02_not_known_menu2 (h menu2 start2)

/-- For the record: on a menu with a single move the bridge criterion holds. -/
theorem n02_bridge_singleton_menu (m : Move) (f : Forest) :
    KnownFrom (bareWord (menu := [m]) (f := f)) endpointState := by
  have key : ∀ r : Run [m] f, r.1 = List.replicate r.1.length m := fun r =>
    List.eq_replicate_iff.2 ⟨rfl, fun x hx => List.mem_singleton.1 (r.2.1 x hx)⟩
  intro r r' h
  have hl : r.1.length = r'.1.length := by simpa [bareWord] using congrArg List.length h
  have : r.1 = r'.1 := by rw [key r, key r', hl]
  simp only [endpointState, this]

/-! ## N03. Nested-return causal depth and shortest-route distance

Encoding. A chain continues on the first exit of each fan, as in Theorem 1. A return-only
run is a sequence of accepted Return moves; it is maximal when no Return is accepted at
its end. -/

/-- Build w as a chain: each split acts on the first exit of the previous one. -/
def chain (f : Forest) (v : Addr) : Word → Forest
  | [] => f
  | s :: w => chain (splitAt f s v) f.next w

theorem chain_splits : ∀ (w : Word) (f : Forest) (v : Addr), v ∈ f.live → Splits f w (chain f v w)
  | [], f, _, _ => .nil f
  | s :: w, f, v, hv => .cons hv (chain_splits w _ _
      (live_splitAt_new f s v (i := 0) (by cases s <;> decide)))

/-- An accepted run of n Return moves. -/
inductive RetRun : Forest → ℕ → Forest → Prop
  | nil (f : Forest) : RetRun f 0 f
  | cons {f g k : Forest} {v : Addr} {C : List Addr} {n : ℕ} :
      step f (.ret v C) = some g → RetRun g n k → RetRun f (n + 1) k

def MaxRetRun (f : Forest) (n : ℕ) : Prop :=
  ∃ k, RetRun f n k ∧ ∀ v C, step k (.ret v C) = none

theorem Splits.inv {f g : Forest} {w : Word} (h : Splits f w g) (hw : WF f) :
    WF g ∧ g.bonds = f.bonds ∧ g.fans.length = f.fans.length + w.length := by
  induction h with
  | nil => exact ⟨hw, rfl, rfl⟩
  | cons hv _ ih =>
    obtain ⟨a, b, c⟩ := ih (wf_splitAt hw _ hv)
    exact ⟨a, b, by rw [c]; simp [splitAt]; omega⟩

theorem fans_closeAt_length {f : Forest} (h : OneReceipt f) {v : Addr} {D : List Addr}
    (hr : receipt f v = some D) : (closeAt f v D).fans.length + 1 = f.fans.length := by
  have key : ∀ L : List (Addr × List Addr), (L.map Prod.fst).Nodup → (v, D) ∈ L →
      (L.filter fun r => decide (r.1 ≠ v)).length + 1 = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons r L ih =>
      intro hn hm
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hm with rfl | hm
      · have : (L.filter fun r => decide (r.1 ≠ v)) = L :=
          List.filter_eq_self.2 fun r hr => decide_eq_true fun e => hn.1 (List.mem_map.2 ⟨r, hr, e⟩)
        rw [List.filter_cons_of_neg (by simp), this]; rfl
      · have hne : r.1 ≠ v := fun e => hn.1 (List.mem_map.2 ⟨(v, D), hm, e.symm⟩)
        rw [List.filter_cons_of_pos (by simpa using hne)]; simpa using ih hn.2 hm
  exact key f.fans h (lookup_eq_some_mem hr)

theorem RetRun.inv {f k : Forest} {n : ℕ} (h : RetRun f n k) (hw : WF f) (hb : f.bonds = []) :
    WF k ∧ k.bonds = [] ∧ k.fans.length + n = f.fans.length := by
  induction h with
  | nil => exact ⟨hw, hb, rfl⟩
  | cons hs _ ih =>
    rcases step_cases hs with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ | ⟨v, C, D, -, he, hr, rfl⟩
    · cases e
    · cases e
    obtain ⟨D', hr', -, ht, -⟩ := enabled_iff.1 he
    rw [hr] at hr'; cases hr'
    obtain ⟨a, b, c⟩ := ih (wf_closeAt hw (lookup_eq_some_mem hr) ht) (by simp [closeAt, hb])
    have := fans_closeAt_length hw.one_receipt hr
    exact ⟨a, b, by omega⟩

/-- In a bond-free well-formed forest with a receipt, some Return is accepted. -/
theorem exists_return {f : Forest} (hw : WF f) (hb : f.bonds = []) (hne : f.fans ≠ []) :
    ∃ v C g, step f (.ret v C) = some g := by
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image f.fans.toFinset Prod.fst
    (by obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨r, List.mem_toFinset.2 hr⟩)
  rw [List.mem_toFinset] at hr
  have hrec : receipt f r.1 = some r.2 := (receipt_iff_mem hw.one_receipt).2 hr
  have he : enabled f r.1 r.2 = true := by
    refine enabled_iff.2 ⟨r.2, hrec, fun _ => Iff.rfl, fun c hc => ?_, by simp [hb]⟩
    rcases hw.child_present r hr c hc with h | ⟨r', hr', rfl⟩
    · exact h
    · exact absurd (hmax r' (List.mem_toFinset.2 hr')) (not_le.2 (hw.child_gt r hr _ hc).1)
  exact ⟨r.1, r.2, closeAt f r.1 r.2, by simp [step, he, hrec]⟩

theorem exists_maxRetRun : ∀ (n : ℕ) (f : Forest), WF f → f.bonds = [] → f.fans.length = n →
    MaxRetRun f n := by
  intro n
  induction n with
  | zero =>
    intro f _ _ hl
    refine ⟨f, .nil f, fun v C => ?_⟩
    simp [step, enabled, receipt, List.length_eq_zero_iff.1 hl, lookup]
  | succ n ih =>
    intro f hw hb hl
    obtain ⟨v, C, g, hs⟩ := exists_return hw hb (by rintro h; simp [h] at hl)
    obtain ⟨hw', hb', hl'⟩ := (RetRun.cons hs (.nil g)).inv hw hb
    obtain ⟨k, hk, hend⟩ := ih g hw' hb' (by omega)
    exact ⟨k, .cons hs hk, hend⟩

theorem maxRetRun_eq {f : Forest} {n : ℕ} (hw : WF f) (hb : f.bonds = []) (h : MaxRetRun f n) :
    n = f.fans.length := by
  obtain ⟨k, hk, hend⟩ := h
  obtain ⟨hw', hb', hl⟩ := hk.inv hw hb
  by_cases he : k.fans = []
  · rw [he] at hl; simpa using hl
  · obtain ⟨v, C, g, hs⟩ := exists_return hw' hb' he
    rw [hend] at hs; cases hs

open ShortestRouteBridge in
theorem dist_leaves (w : Word) : ShortestRouteBridge.dist 1 (leaves w) = halfCeil (gain w) := by
  rw [dist_eq (by simp [leaves, run])]; simp [leaves, run]

open ShortestRouteBridge in
/-- N03 bridge criterion, for every chain of k nested fans. -/
theorem n03_bridge (w : Word) :
    MaxRetRun (chain (seeds 1) 0 w) w.length ∧
    (∀ n, MaxRetRun (chain (seeds 1) 0 w) n → n = w.length) ∧
    ((∀ w' : Word, leaves w' = leaves w → w.length ≤ w'.length) → w.length = ShortestRouteBridge.dist 1 (leaves w)) := by
  obtain ⟨hw, hb, hl⟩ := Splits.inv (chain_splits w (seeds 1) 0 (by decide)) (wf_seeds 1)
  have hl' : (chain (seeds 1) 0 w).fans.length = w.length := by simpa [seeds] using hl
  refine ⟨exists_maxRetRun _ _ hw hb hl', fun n h => (maxRetRun_eq hw hb h).trans hl', fun hs => ?_⟩
  rw [dist_leaves]
  refine le_antisymm ?_ (halfCeil_le_length w)
  have := hs (greedy (gain w)) (by simp [leaves, run, gain_greedy])
  rwa [length_greedy] at this

open ShortestRouteBridge in
/-- The second equality is not vacuous: for every k some shortest chain of length k exists. -/
theorem n03_every_k (k : ℕ) : ∃ w : Word, w.length = k ∧
    MaxRetRun (chain (seeds 1) 0 w) k ∧ k = ShortestRouteBridge.dist 1 (leaves w) := by
  refine ⟨List.replicate k .T, by simp, ?_, ?_⟩
  · simpa using (n03_bridge (List.replicate k .T)).1
  · rw [dist_leaves, gain_replicate]; simp [Split.gain, halfCeil]

open ShortestRouteBridge in
/-- N03 analogy criterion: two D splits give two returns but distance one. -/
theorem n03_analogy : ∃ (w : Word) (g : Forest) (n : ℕ), Splits (seeds 1) w g ∧ MaxRetRun g n ∧
    (n ≠ g.fans.length ∨ n ≠ ShortestRouteBridge.dist 1 (count g)) := by
  have hs : Splits (seeds 1) [.D, .D] (chain (seeds 1) 0 [.D, .D]) := chain_splits _ _ _ (by decide)
  refine ⟨_, _, 2, hs, (n03_bridge [.D, .D]).1, Or.inr ?_⟩
  have : count (chain (seeds 1) 0 [.D, .D]) = 3 := by rw [hs.count_eq]; rfl
  rw [this, dist_eq (by decide)]; decide

/-! ## N05. State closure and history closure

Encoding. Histories are legal runs on a declared finite menu, as in N02. A history repeats
a state key when two of its prefixes of different lengths end in the same key. -/

def Repeats (f : Forest) (r : List Move) : Prop :=
  ∃ i j, i < j ∧ j ≤ r.length ∧ stateKey (exec f (r.take i)) = stateKey (exec f (r.take j))

def histories (menu : List Move) (f : Forest) : Set (List Move) := {r | OnMenu menu f r}

def N05Bridge (menu : List Move) (f : Forest) : Prop :=
  ∃ D, (∀ r ∈ histories menu f, D < r.length → Repeats f r) ∧ (histories menu f).Finite

def N05Analogy (menu : List Move) (f : Forest) : Prop :=
  ((fun r => stateKey (exec f r)) '' histories menu f).Finite ∧
    ∃ H : ℕ → List Move, Function.Injective H ∧ (∀ n, H n ∈ histories menu f) ∧
      ∀ n, n ≤ (H n).length

/-- Menu with one cycle: split the seed and return that cohort. -/
def menuCycle : List Move := [D_ 0, R_ 0 [1, 2]]

theorem cycle_cases : ∀ r, OnMenu menuCycle (seeds 1) r →
    r = [] ∨ r = [D_ 0] ∨ r = [D_ 0, R_ 0 [1, 2]] ∨ r = [D_ 0, R_ 0 [1, 2], D_ 0] := by
  rintro (_ | ⟨m, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, r⟩⟩⟩⟩) ⟨hm, hl⟩
  · exact Or.inl rfl
  · have := hm m (by simp); simp only [menuCycle, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hl (by decide)
  · have h1 := hm m (by simp); have h2 := hm m2 (by simp)
    simp only [menuCycle, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd hl (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hl (by decide)
    · exact absurd hl (by decide)
  · have h1 := hm m (by simp); have h2 := hm m2 (by simp); have h3 := hm m3 (by simp)
    simp only [menuCycle, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      first | exact Or.inr (Or.inr (Or.inr rfl)) | exact absurd hl (by decide)
  · have h1 := hm m (by simp); have h2 := hm m2 (by simp); have h3 := hm m3 (by simp)
    have h4 := hm m4 (by simp)
    simp only [menuCycle, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3 h4
    have hl4 : legal (seeds 1) [m, m2, m3, m4] = true := by
      have pre : ∀ (f : Forest) (a b : List Move), legal f (a ++ b) = true → legal f a = true := by
        intro f a b
        induction a generalizing f with
        | nil => simp [legal]
        | cons x a ih =>
          intro h; simp only [List.cons_append, legal] at h ⊢
          cases hs : step f x with
          | none => simp [hs] at h
          | some g => simp only [hs] at h; exact ih g h
      exact pre _ [m, m2, m3, m4] r hl
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      rcases h4 with rfl | rfl <;> exact absurd hl4 (by decide)

theorem cycle_key : stateKey (seeds 1) = stateKey (exec (seeds 1) [D_ 0, R_ 0 [1, 2]]) := by
  rw [show exec (seeds 1) [D_ 0, R_ 0 [1, 2]] = ⟨[0], [], [], 3⟩ by decide]; rfl

/-- N05 bridge criterion holds, non-vacuously, on the one-cycle menu. -/
theorem n05_bridge_cycle : N05Bridge menuCycle (seeds 1) := by
  refine ⟨1, fun r hr hD => ?_, ?_⟩
  · refine ⟨0, 2, by omega, hD, ?_⟩
    rcases cycle_cases r hr with rfl | rfl | rfl | rfl
    · simp at hD
    · simp at hD
    · exact cycle_key
    · exact cycle_key
  · refine (Set.toFinite ({[], [D_ 0], [D_ 0, R_ 0 [1, 2]], [D_ 0, R_ 0 [1, 2], D_ 0]} :
      Set (List Move))).subset fun r hr => ?_
    simpa using cycle_cases r hr

theorem n05_not_analogy_cycle : ¬ N05Analogy menuCycle (seeds 1) := by
  rintro ⟨-, H, -, hH, hlen⟩
  have := hlen 4
  rcases cycle_cases _ (hH 4) with h | h | h | h <;> rw [h] at this <;> simp at this

/-- Menu with one idempotent bond. -/
def menuBond : List Move := [B_ 0 [1]]

def bonded : Forest := exec (seeds 2) [B_ 0 [1]]

theorem cons_run {f g : Forest} {m : Move} {r : List Move} (hs : step f m = some g) :
    legal f (m :: r) = legal g r ∧ exec f (m :: r) = exec g r := by
  simp only [legal, exec, hs, Option.getD_some, and_self]

theorem rep_run {g : Forest} {m : Move} (hs : step g m = some g) :
    ∀ n, legal g (List.replicate n m) = true ∧ exec g (List.replicate n m) = g
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by rw [List.replicate_succ, (cons_run hs).1, (cons_run hs).2]; exact rep_run hs n

theorem bond_rep (n : ℕ) : legal (seeds 2) (List.replicate (n + 1) (B_ 0 [1])) = true ∧
    exec (seeds 2) (List.replicate (n + 1) (B_ 0 [1])) = bonded := by
  have hs : step (seeds 2) (B_ 0 [1]) = some bonded := by decide
  rw [List.replicate_succ, (cons_run hs).1, (cons_run hs).2]
  exact rep_run (by decide) n

theorem bond_cases {r : List Move} (h : r ∈ histories menuBond (seeds 2)) :
    r = List.replicate r.length (B_ 0 [1]) :=
  List.eq_replicate_iff.2 ⟨rfl, fun x hx => List.mem_singleton.1 (h.1 x hx)⟩

/-- N05 analogy criterion holds on the menu with an idempotent bond. -/
theorem n05_analogy_bond : N05Analogy menuBond (seeds 2) := by
  refine ⟨(Set.toFinite ({stateKey (seeds 2), stateKey bonded} : Set _)).subset ?_,
    fun n => List.replicate (n + 1) (B_ 0 [1]), fun a b h => ?_, fun n => ⟨fun m hm => ?_, (bond_rep n).1⟩,
    fun n => by simp⟩
  · rintro _ ⟨r, hr, rfl⟩
    rw [bond_cases hr]
    cases r.length with
    | zero => exact Or.inl rfl
    | succ n => right; simp only [(bond_rep n).2]; rfl
  · simpa using congrArg List.length h
  · rw [(List.mem_replicate.1 hm).2]; simp [menuBond]

theorem n05_not_bridge_bond : ¬ N05Bridge menuBond (seeds 2) := by
  rintro ⟨-, -, hfin⟩
  obtain ⟨-, H, hinj, hH, -⟩ := n05_analogy_bond
  exact Set.infinite_of_injective_forall_mem hinj hH hfin

/-! ## N10. Direct bonds and forward-move selection

Encoding. The donor is rooted at 0 and the receiver at 1. Direct bonds pair the i-th leaf
of the donor with the i-th leaf of the receiver, owned by the donor leaf. An exact shape
match means the two stored receipt trees have the same plan. A scenario is a matched
forest together with a legal next split at a terminal receiver leaf. -/

def pairBonds (f : Forest) : List Move :=
  ((below f (f.next + 1) 0).zip (below f (f.next + 1) 1)).map fun p => B_ p.1 [p.2]

def matched : List Move := [D_ 0, D_ 1, T_ 2, T_ 4] ++ pairBonds (exec (seeds 2) [D_ 0, D_ 1, T_ 2, T_ 4])
def matchedF : Forest := exec (seeds 2) matched

def ShapeMatch (f : Forest) : Prop := extract (shapeOf f 0) = extract (shapeOf f 1)

/-- Bond incidence at the receiver leaf v. -/
def bondView (f : Forest) (v : Addr) : List Bond := f.bonds.filter fun b => mem v b.ends

theorem n10_fixture : legal (seeds 2) matched = true ∧ ShapeMatch matchedF ∧
    extract (shapeOf matchedF 1) = .two .ter .unit ∧ matchedF.bonds.length = 4 ∧
    bondView matchedF 5 ≠ [] := by
  refine ⟨by decide, ?_⟩
  unfold ShapeMatch; decide

/-- Scenarios: a matched forest, a bonded terminal receiver leaf, and a legal next split. -/
abbrev Scen := {x : Forest × Addr × Split // ShapeMatch x.1 ∧ x.2.1 ∈ below x.1 (x.1.next + 1) 1 ∧
  bondView x.1 x.2.1 ≠ [] ∧ (step x.1 (.split x.2.2 x.2.1)).isSome = true}

/-- N10 analogy criterion. -/
theorem n10_analogy : (∃ f v, ShapeMatch f ∧ v ∈ below f (f.next + 1) 1 ∧ bondView f v ≠ [] ∧
      (step f (.split .D v)).isSome = true ∧ (step f (.split .T v)).isSome = true) ∧
    ¬ KnownFrom (fun x : Scen => bondView x.1.1 x.1.2.1) (fun x => x.1.2.2) := by
  obtain ⟨-, hm, -, -, hb⟩ := n10_fixture
  refine ⟨⟨matchedF, 5, hm, by decide, hb, by decide, by decide⟩, fun h => ?_⟩
  have := h ⟨(matchedF, 5, .D), hm, by decide, hb, by decide⟩ ⟨(matchedF, 5, .T), hm, by decide, hb, by decide⟩ rfl
  cases this

/-- The second conjunct of the N10 bridge criterion fails in every forest: bonds never rule
out D or T at a terminal receiver. -/
theorem n10_not_bridge (f : Forest) (v : Addr) (hv : v ∈ f.live) :
    ¬ ∃ s : Split, step f (.split s v) = none ∧ (step { f with bonds := [] } (.split s v)).isSome = true := by
  rintro ⟨s, h, -⟩
  simp [step, mem, hv] at h

end Prereg001Graph
