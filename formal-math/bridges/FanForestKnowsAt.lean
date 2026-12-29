import AbcConjecture.Foundations.Tiling.PatternTensors.Basic
import ShortestRoute
import ReadoutHistory

/-!
# Bridge: fan forests and gln's KnowsAt

Connects the frozen graph interface of N. J. Bocker, "An Ontology of Math from First
Principles" (rev. 04, §01-§07, §10, §11, §A.1, §A.5, §A.6) to KnowsAt in constantterm/gln (commit 9924a35,
AbcConjecture/Foundations/Tiling/PatternTensors/Basic.lean), imported directly.
Lean 4.34.1, Mathlib d13f23b.

## What KnowsAt means
A WeightedPlacedTensor has finitely many legs V, each with a finite alphabet X v and a
position y v in the Euclidean plane. A family of scenarios S assigns each scenario s one
letter φ s v on every leg. KnowsAt a φ p lab says: whenever two scenarios agree on every
leg placed at p, they have the same label lab. In gln this licenses replacing one tensor
by another through maps that act separately at each point (IsPatternTensor.img).

## Reuse
Op, Split, Split.gain, Word and run come from ShortestRoute.lean (Op is gfy-proofs' Op).
The entropy lemma and gfy's trajectory come from ReadoutHistory.lean. gfy-proofs has no
Lean model of the live graph, so the model below is written from the paper.

## What follows the paper
- Addresses are handed out in order and the allocator is never rewound (§02, §03, §06).
- At most one active receipt per source (§01, §03); proved for every reachable forest.
- B takes nonempty live endpoints (§01, §05) and is idempotent (§A.5), up to endpoint order.
- Bonds do not block splits (§07, §11, §A.6).
- A refused move changes nothing (§04). Its reason is recorded outside the state (§A.1).
- The state key (L, F, B) ignores the allocator and list order (§01, §A.1, §A.5).

## Modeling choices of this bridge (not stated in the paper)
1. Sets of occurrences are stored as lists; receipts, cohorts, bonds and the state key are
   compared by membership. Per-address records keep list order.
2. "Live endpoints" of B is read as terminal occurrences, and an owned bond needs a present
   owner. An empty bond is refused.
3. Refusal checks run in the order receipt, cohort, terminality, bonds. Among several
   failing children or holds, the first in list order is reported. The names are ours.
4. The general theorems quantify over arbitrary Forest values, including unreachable ones,
   unless they assume WF. The fixtures are reachable.
5. Each address stores its own record: terminality, its receipt, and the owners of bonds
   touching it. The paper does not say where this information is stored.
6. Placing records at points of the plane is a choice of this bridge. The paper's
   addresses have no geometry, and T implies no spatial orientation.
7. KnowsAt is relative to a chosen finite family of forests. Masses are 1 and gln's
   weights are 0.
8. Not modelled: the arithmetic compiler, the two-rail comparator, stage loans and handles,
   the "outside the menu" outcome of §A.5, and gln's arrays, closed arrays and gluing.
-/

namespace FanForestKnowsAt

open AbcFoundations AbcFoundations.Tiling AbcFoundations.Tiling.PatternTensors
open ShortestRouteBridge

/-! ## 1. What gln's KnowsAt says -/

section Generic
variable {S : Type} {a : WeightedPlacedTensor} {φ : S → ∀ v, a.X v} {p : E2} {M : Type} {lab : S → M}

/-- Everything visible at the point p in scenario s: the letters on all legs placed at p. -/
def viewAt (a : WeightedPlacedTensor) (φ : S → ∀ v, a.X v) (p : E2) (s : S) :
    ∀ v : {v : a.V // a.y v = p}, a.X v := fun v => φ s v

/-- KnowsAt is exactly Mathlib's FactorsThrough, applied to the view at p. -/
theorem knowsAt_iff_factorsThrough :
    KnowsAt a φ p lab ↔ Function.FactorsThrough lab (viewAt a φ p) :=
  ⟨fun h _ _ he => h _ _ fun v hv => congrFun he ⟨v, hv⟩,
    fun h _ _ he => h (funext fun v => he v.1 v.2)⟩

/-- Equivalently, some decoder reads the label off the view at p. -/
theorem knowsAt_iff_exists_decoder [Nonempty M] :
    KnowsAt a φ p lab ↔ ∃ e, lab = e ∘ viewAt a φ p :=
  knowsAt_iff_factorsThrough.trans (Function.factorsThrough_iff _)

/-- A point with no legs knows only constant labels. -/
theorem knowsAt_empty_iff (hp : ∀ v, a.y v ≠ p) :
    KnowsAt a φ p lab ↔ ∀ s t, lab s = lab t :=
  ⟨fun h s t => h s t fun v hv => absurd hv (hp v), fun h s t _ => h s t⟩

/-- Link to the readout bridge: a label known at p has at most the entropy of the view at p. -/
theorem entropy_le_of_knowsAt (h : KnowsAt a φ p lab) (A : Finset S) :
    A.entropy lab ≤ A.entropy (viewAt a φ p) :=
  ReadoutHistoryBridge.finset_entropy_le_of_factorsThrough (knowsAt_iff_factorsThrough.1 h)

end Generic

/-! ### Encoding any finite family of observations as a gln pattern tensor -/

section Obs
variable {S V W : Type} [Fintype S] [Fintype V] [DecidableEq V]

/-- The finite alphabet of leg v: the values it actually takes. -/
abbrev Letter (obs : V → S → W) (v : V) : Type := Set.range (obs v)

noncomputable instance (obs : V → S → W) (v : V) : Fintype (Letter obs v) := Fintype.ofFinite _

/-- One leg per observation, placed at y v; each scenario contributes mass μ s. -/
noncomputable def obsTensor (obs : V → S → W) (y : V → E2) (μ : S → ℚ) : WeightedPlacedTensor where
  V := V
  X := Letter obs
  T x := ∑ s, haveI := Classical.propDecidable (x = fun v => Set.rangeFactorization (obs v) s)
    if x = fun v => Set.rangeFactorization (obs v) s then μ s else 0
  y := y
  wt _ _ := 0
  w0 := 0

noncomputable def obsPattern (obs : V → S → W) (y : V → E2) (μ : S → ℚ) (s : S) :
    ∀ v, (obsTensor obs y μ).X v := fun v => Set.rangeFactorization (obs v) s

/-- Shorthand: the point p knows lab through the observations obs. -/
def Seen (obs : V → S → W) (y : V → E2) (p : E2) {M : Type} (lab : S → M) : Prop :=
  KnowsAt (obsTensor obs y fun _ => 1) (obsPattern obs y fun _ => 1) p lab

variable {obs : V → S → W} {y : V → E2} {μ : S → ℚ} {p : E2} {M : Type} {lab : S → M}

theorem isPatternTensor_obs : IsPatternTensor (obsTensor obs y μ) μ (obsPattern obs y μ) :=
  fun _ => rfl

theorem tot_obs (x : ∀ v, (obsTensor obs y μ).X v) : (obsTensor obs y μ).tot x = 0 := by
  simp [WeightedPlacedTensor.tot, obsTensor]

theorem knowsAt_obs_iff :
    KnowsAt (obsTensor obs y μ) (obsPattern obs y μ) p lab ↔
      ∀ s t, (∀ v, y v = p → obs v s = obs v t) → lab s = lab t :=
  ⟨fun h s t he => h s t fun v hv => Subtype.ext (he v hv),
    fun h s t he => h s t fun v hv => congrArg Subtype.val (he v hv)⟩

theorem seen_iff : Seen obs y p lab ↔ ∀ s t, (∀ v, y v = p → obs v s = obs v t) → lab s = lab t :=
  knowsAt_obs_iff

/-- One observation at the origin. -/
def SeenBy (o : S → W) {M : Type} (lab : S → M) : Prop := Seen (fun _ : Unit => o) (fun _ => 0) 0 lab

theorem seenBy_iff {o : S → W} : SeenBy o lab ↔ Function.FactorsThrough lab o :=
  seen_iff.trans ⟨fun h s t he => h s t fun _ _ => he, fun h _ _ he => h (he () rfl)⟩

theorem not_seenBy {o : S → W} (s t : S) (he : o s = o t) (hne : lab s ≠ lab t) : ¬ SeenBy o lab :=
  fun h => hne (seenBy_iff.1 h he)

/-- A caveat: KnowsAt ignores the masses μ. Two scenarios of mass zero can make it fail
although the tensor itself is zero. -/
theorem knowsAt_ignores_mass :
    (obsTensor (fun _ : Unit => fun _ : Bool => ()) (fun _ => 0) fun _ => 0).T = 0 ∧
    ¬ KnowsAt (obsTensor (fun _ : Unit => fun _ : Bool => ()) (fun _ => 0) fun _ => 0)
      (obsPattern _ _ _) 0 (id : Bool → Bool) :=
  ⟨funext fun _ => by simp [obsTensor],
    fun h => Bool.noConfusion (knowsAt_obs_iff.1 h true false fun _ _ => rfl)⟩

/-- gln's local transformation: if every leg of a second encoding is known, at its own
point, from the first encoding, the second is a local image of the first. -/
theorem obs_img {V' W' : Type} [Fintype V'] [DecidableEq V'] {obs' : V' → S → W'} {y' : V' → E2}
    (h : ∀ v, KnowsAt (obsTensor obs y μ) (obsPattern obs y μ) (y' v) (obs' v)) :
    (obsTensor obs' y' μ).Img (obsTensor obs y μ) :=
  isPatternTensor_obs.img isPatternTensor_obs
    (fun v => (h v).mono fun _ _ he => Subtype.ext he)
    fun _ => by rw [tot_obs, tot_obs]

end Obs

/-! ## 2. A minimal model of the paper's live graph (§01, §A.1) -/

/-- An address names one occurrence. -/
abbrev Addr := ℕ

/-- A bond: an endpoint set and an optional owner (none = unowned). -/
structure Bond where
  owner : Option Addr
  ends : List Addr
  deriving DecidableEq, Repr

/-- Live state: terminal occurrences, active fan receipts (source, cohort), bonds,
and the next fresh address. -/
structure Forest where
  live : List Addr
  fans : List (Addr × List Addr)
  bonds : List Bond
  next : Addr
  deriving DecidableEq, Repr

def mem (c : Addr) (L : List Addr) : Bool := decide (c ∈ L)

/-- The cohort recorded for source v. -/
def lookup (v : Addr) : List (Addr × List Addr) → Option (List Addr)
  | [] => none
  | (u, D) :: rest => if u = v then some D else lookup v rest

def receipt (f : Forest) (v : Addr) : Option (List Addr) := lookup v f.fans

/-- Two lists have the same members. -/
def sameSet (C D : List Addr) : Bool := C.all (fun c => mem c D) && D.all (fun c => mem c C)

/-- The bond condition of §01: ω_b = v ∨ S_b ∩ C_v = ∅. -/
def bondOK (v : Addr) (C : List Addr) (b : Bond) : Bool :=
  decide (b.owner = some v) || C.all (fun c => !mem c b.ends)

theorem sameSet_iff {C D : List Addr} : sameSet C D = true ↔ ∀ c, c ∈ C ↔ c ∈ D := by
  simp only [sameSet, mem, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h c => ⟨h.1 c, h.2 c⟩, fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩⟩

/-- Return guard for the request R(v; C): matching receipt, terminal children, bond condition. -/
def enabled (f : Forest) (v : Addr) (C : List Addr) : Bool :=
  match receipt f v with
  | none => false
  | some D => sameSet C D && D.all (fun c => mem c f.live) && f.bonds.all (bondOK v D)

/-- The paper's displayed equivalence, under its receipt and terminality presuppositions. -/
theorem enabled_iff_bonds {f : Forest} {v : Addr} {C D : List Addr}
    (hr : receipt f v = some D) (hm : sameSet C D = true) (ht : ∀ c ∈ D, c ∈ f.live) :
    enabled f v C = true ↔ ∀ b ∈ f.bonds, b.owner = some v ∨ ∀ c ∈ D, c ∉ b.ends := by
  simp only [enabled, hr, hm, bondOK, mem, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, true_and]
  exact and_iff_right ht

theorem enabled_iff {f : Forest} {v : Addr} {C : List Addr} :
    enabled f v C = true ↔ ∃ D, receipt f v = some D ∧ (∀ c, c ∈ C ↔ c ∈ D) ∧
      (∀ c ∈ D, c ∈ f.live) ∧ ∀ b ∈ f.bonds, b.owner = some v ∨ ∀ c ∈ D, c ∉ b.ends := by
  unfold enabled
  cases receipt f v with
  | none => simp
  | some D =>
    simp only [Option.some.injEq, exists_eq_left', sameSet_iff, bondOK, mem, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, and_assoc]

/-! ### Addressed moves -/

def arity : Split → ℕ
  | .D => 2
  | .T => 3

def fresh (n k : ℕ) : List Addr := (List.range k).map (n + ·)

/-- k supplied seed ports 0, …, k-1. -/
def seeds (k : ℕ) : Forest := ⟨List.range k, [], [], k⟩

/-- Count readout: number of terminal occurrences. -/
def count (f : Forest) : ℕ := f.live.length

def present (f : Forest) (c : Addr) : Bool := mem c f.live || (receipt f c).isSome

def splitAt (f : Forest) (s : Split) (v : Addr) : Forest :=
  ⟨f.live.erase v ++ fresh f.next (arity s), (v, fresh f.next (arity s)) :: f.fans,
    f.bonds, f.next + arity s⟩

def closeAt (f : Forest) (v : Addr) (D : List Addr) : Forest :=
  ⟨v :: f.live.filter (fun c => !mem c D), f.fans.filter (fun r => decide (r.1 ≠ v)),
    f.bonds.filter (fun b => decide (b.owner ≠ some v)), f.next⟩

inductive Move where
  | split (s : Split) (v : Addr)
  | bond (b : Bond)
  | ret (v : Addr) (C : List Addr)
  deriving DecidableEq, Repr

/-- The bare move kind, in gfy's alphabet. -/
def Move.kind : Move → Op
  | .split s _ => s.toOp
  | .bond _ => .B
  | .ret _ _ => .R

/-- Two bonds with the same owner and the same endpoint set. -/
def sameBond (b b' : Bond) : Bool := decide (b.owner = b'.owner) && sameSet b.ends b'.ends

def step (f : Forest) (m : Move) : Option Forest :=
  match m with
  | .split s v => if mem v f.live then some (splitAt f s v) else none
  | .bond b =>
    if !b.ends.isEmpty && b.ends.all (fun c => mem c f.live) && b.owner.all (present f) then
      some (if f.bonds.any (sameBond b) then f else { f with bonds := b :: f.bonds })
    else none
  | .ret v C =>
    if enabled f v C then (receipt f v).map (closeAt f v) else none

/-- Run a history; a refused move leaves the state unchanged. -/
def exec (f : Forest) : List Move → Forest
  | [] => f
  | m :: ms => exec ((step f m).getD f) ms

/-- Whether every move of a history is accepted. -/
def legal (f : Forest) : List Move → Bool
  | [] => true
  | m :: ms => match step f m with
    | none => false
    | some g => legal g ms

theorem refused_unchanged {f : Forest} {m : Move} (h : step f m = none) : exec f [m] = f := by
  simp [exec, h]

theorem count_splitAt {f : Forest} (s : Split) {v : Addr} (hv : v ∈ f.live) :
    count (splitAt f s v) = count f + s.gain := by
  have hpos : 0 < f.live.length := List.length_pos_of_mem hv
  simp only [count, splitAt, fresh, List.length_append, List.length_erase_of_mem hv,
    List.length_map, List.length_range]
  cases s <;> simp [arity, Split.gain] <;> omega

/-- A history of accepted splits, at any addresses. -/
inductive Splits : Forest → Word → Forest → Prop
  | nil (f : Forest) : Splits f [] f
  | cons {f g : Forest} {s : Split} {v : Addr} {w : Word} :
      v ∈ f.live → Splits (splitAt f s v) w g → Splits f (s :: w) g

/-- Theorem 1's remark that every choice of address gives the same leaf count,
tied to the count semantics of ShortestRoute. -/
theorem Splits.count_eq {f g : Forest} {w : Word} (h : Splits f w g) :
    count g = run (count f) w := by
  induction h with
  | nil => rfl
  | cons hv _ ih => rw [ih, count_splitAt _ hv]; simp [run, gain, Nat.add_assoc]

/-! ### Per-address records -/

/-- What is stored at one address: whether it is terminal, its own receipt, and the
owners of the bonds that touch it. -/
structure Rec where
  live : Bool
  fan : Option (List Addr)
  holds : List (Option Addr)
  deriving DecidableEq, Repr

def recAt (f : Forest) (c : Addr) : Rec :=
  ⟨mem c f.live, receipt f c, (f.bonds.filter (fun b => mem c b.ends)).map Bond.owner⟩

/-- The guard computed from per-address records alone. -/
def free (v : Addr) (r : Rec) : Bool := r.live && r.holds.all (fun o => decide (o = some v))

def localGuard (r : Addr → Rec) (v : Addr) (C : List Addr) : Bool :=
  match (r v).fan with
  | none => false
  | some D => sameSet C D && D.all (fun c => free v (r c))

theorem free_iff (f : Forest) (v c : Addr) :
    free v (recAt f c) = true ↔ c ∈ f.live ∧ ∀ b ∈ f.bonds, c ∈ b.ends → b.owner = some v := by
  simp [free, recAt, mem, imp_iff_not_or]

theorem localGuard_eq (f : Forest) (v : Addr) (C : List Addr) :
    localGuard (recAt f) v C = enabled f v C := by
  rw [Bool.eq_iff_iff, enabled_iff]
  unfold localGuard
  have hfan : (recAt f v).fan = receipt f v := rfl
  rw [hfan]
  cases receipt f v with
  | none => simp
  | some D =>
    simp only [Option.some.injEq, exists_eq_left', sameSet_iff, Bool.and_eq_true,
      List.all_eq_true, free_iff]
    refine and_congr Iff.rfl ⟨fun h => ⟨fun c hc => (h c hc).1, fun b hb => ?_⟩,
        fun h c hc => ⟨h.1 c hc, fun b hb hcb => (h.2 b hb).resolve_right fun hn => hn c hc hcb⟩⟩
    by_cases ho : b.owner = some v
    · exact Or.inl ho
    · exact Or.inr fun c hc hcb => ho ((h c hc).2 b hb hcb)

/-- Locality: the guard for R(v; C) depends only on the receipt at v and the records at
the members of C. -/
theorem enabled_congr_receipt {f g : Forest} {v : Addr} {C : List Addr}
    (hv : receipt f v = receipt g v) (hC : ∀ c ∈ C, recAt f c = recAt g c) :
    enabled f v C = enabled g v C := by
  rw [← localGuard_eq, ← localGuard_eq]
  unfold localGuard
  have hv' : (recAt f v).fan = (recAt g v).fan := hv
  rw [hv']
  cases (recAt g v).fan with
  | none => rfl
  | some D =>
    simp only
    cases hs : sameSet C D with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      have hsub : ∀ c ∈ D, c ∈ C := fun c => (sameSet_iff.1 hs c).2
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall₂_congr fun c hc => by rw [hC c (hsub c hc)]

theorem enabled_congr {f g : Forest} {v : Addr} {C : List Addr}
    (hv : recAt f v = recAt g v) (hC : ∀ c ∈ C, recAt f c = recAt g c) :
    enabled f v C = enabled g v C :=
  enabled_congr_receipt (congrArg Rec.fan hv) hC

/-! ### The hold family of an enabled fan -/

/-- Add one unowned hold on the exit c. -/
def hold (f : Forest) (c : Addr) : Forest := { f with bonds := ⟨none, [c]⟩ :: f.bonds }

theorem recAt_hold_ne (f : Forest) {c d : Addr} (h : d ≠ c) : recAt (hold f c) d = recAt f d := by
  simp [recAt, hold, mem, receipt, h]
  rfl

theorem enabled_hold {f : Forest} {v c : Addr} {C : List Addr} (h : enabled f v C = true)
    (hc : c ∈ C) : enabled (hold f c) v C = false := by
  obtain ⟨D, hr, hCD, -, -⟩ := enabled_iff.1 h
  have hr' : receipt (hold f c) v = some D := hr
  rw [Bool.eq_false_iff]
  intro he
  obtain ⟨D', hr2, -, -, hb⟩ := enabled_iff.1 he
  rw [hr'] at hr2
  cases hr2
  rcases hb ⟨none, [c]⟩ (by simp [hold]) with h1 | h1
  · simp at h1
  · exact h1 c ((hCD c).1 hc) (by simp)

/-- Either the given forest, or the same forest with one exit held. -/
def holdFamily (f : Forest) (C : List Addr) : Option (Fin C.length) → Forest
  | none => f
  | some i => hold f C[i]

/-! ## 3. The bridge: where the Return guard is known -/

section Bridge
variable {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
  {F : S → Forest} {addr : V → Addr} {y : V → E2} {p : E2} {v : Addr} {C : List Addr}

/-- Each leg carries the record of one address. -/
def records (F : S → Forest) (addr : V → Addr) : V → S → Rec := fun w s => recAt (F s) (addr w)

/-- The guard of R(v; C) across the family F. -/
def guard (F : S → Forest) (v : Addr) (C : List Addr) : S → Bool := fun s => enabled (F s) v C

/-- Some leg carrying the record of c sits at p. -/
def At (addr : V → Addr) (y : V → E2) (p : E2) (c : Addr) : Prop := ∃ w, addr w = c ∧ y w = p

/-- Sufficiency, for every family of forests: if the records of v and of all exits in C
sit at p, then p knows the guard of R(v; C). -/
theorem guard_known (hv : At addr y p v) (hC : ∀ c ∈ C, At addr y p c) :
    Seen (records F addr) y p (guard F v C) := by
  refine seen_iff.2 fun s t he => ?_
  have key : ∀ c, At addr y p c → recAt (F s) c = recAt (F t) c := by
    rintro _ ⟨w, rfl, hw⟩
    exact he w hw
  exact enabled_congr (key v hv) fun c hc => key c (hC c hc)

/-- Necessity: if two forests differ, among the observed records, only at c and disagree
on the guard, then the guard is known at p only if c's record sits at p. -/
theorem at_of_guard_known {c : Addr} {s t : S} (hk : Seen (records F addr) y p (guard F v C))
    (hsame : ∀ w, addr w ≠ c → recAt (F s) (addr w) = recAt (F t) (addr w))
    (hne : guard F v C s ≠ guard F v C t) : At addr y p c := by
  by_contra hn
  exact hne (seen_iff.1 hk s t fun w hw => hsame w fun hc => hn ⟨w, hc, hw⟩)

end Bridge

section Hold
variable {f : Forest} {v : Addr} {C : List Addr}

/-- Legs of the hold family: none carries the source v, some i carries the i-th exit. -/
def holdAddr (v : Addr) (C : List Addr) : Option (Fin C.length) → Addr
  | none => v
  | some i => C[i]

/-- Take any forest in which R(v; C) is enabled and any placement of the
records of v and its exits. Across the family "no extra hold, or one exit held", a point p
knows the guard exactly when the record of every exit sits at p. -/
theorem guard_known_iff (h : enabled f v C = true) (hnd : C.Nodup) (hvC : v ∉ C)
    (y : Option (Fin C.length) → E2) (p : E2) :
    Seen (records (holdFamily f C) (holdAddr v C)) y p (guard (holdFamily f C) v C) ↔
      ∀ i : Fin C.length, y (some i) = p := by
  constructor
  · intro hk i
    obtain ⟨w, hw, hy⟩ := at_of_guard_known (c := C[i]) (s := none) (t := some i) hk
      (fun w hw => (recAt_hold_ne f hw).symm)
      (by
        change enabled f v C ≠ enabled (hold f C[i]) v C
        rw [h, enabled_hold (c := C[i]) h (List.getElem_mem i.2)]
        simp)
    rcases w with _ | j
    · have hw' : v = C[i] := hw
      exact absurd (hw' ▸ List.getElem_mem i.2) hvC
    · have : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hw)
      exact this ▸ hy
  · intro hy
    refine seen_iff.2 fun s t he => enabled_congr_receipt ?_ fun c hc => ?_
    · rcases s with _ | _ <;> rcases t with _ | _ <;> rfl
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact he (some ⟨i, hi⟩) (hy _)

/-- Consequence: if the exits of a fan sit at distinct points, no point knows the guard. -/
theorem no_point_knows_of_spread (h : enabled f v C = true) (hnd : C.Nodup) (hvC : v ∉ C)
    (hlen : 2 ≤ C.length) {y : Option (Fin C.length) → E2} (hy : Function.Injective y) (p : E2) :
    ¬ Seen (records (holdFamily f C) (holdAddr v C)) y p (guard (holdFamily f C) v C) := by
  intro hk
  have hall := (guard_known_iff h hnd hvC y p).1 hk
  have := hy ((hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm)
  simp at this

end Hold

/-! ### gln's local transformations applied to the guard -/

section Transform
variable {S V Q : Type} [Fintype S] [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
  {F : S → Forest} {addr : V → Addr} {y : V → E2}

/-- A tensor holding only the guard bits of several Return requests is a local image
(gln's WeightedPlacedTensor.Img) of the tensor holding the per-address records. -/
theorem guardTensor_img (src : Q → Addr) (coh : Q → List Addr) (z : Q → E2) (μ : S → ℚ)
    (hv : ∀ q, At addr y (z q) (src q)) (hC : ∀ q, ∀ c ∈ coh q, At addr y (z q) c) :
    (obsTensor (fun q => guard F (src q) (coh q)) z μ).Img (obsTensor (records F addr) y μ) :=
  obs_img fun q => guard_known (hv q) (hC q)

/-- Adding the guard bit as an extra leg at a point that already knows it does not raise
gln's value ex, and the added leg keeps everything that point knew. -/
theorem guard_leg_free {p : E2} {v : Addr} {C : List Addr} (μ : S → ℚ)
    (hv : At addr y p v) (hC : ∀ c ∈ C, At addr y p c) (Φ : Flat) {G : ℝ} (hG : 0 < G) :
    (ext (obsTensor (records F addr) y μ) μ (obsPattern (records F addr) y μ) (guard F v C)
        fun _ : Unit => p).ex Φ G ≤ (obsTensor (records F addr) y μ).ex Φ G ∧
    KnowsAt (ext (obsTensor (records F addr) y μ) μ (obsPattern (records F addr) y μ) (guard F v C)
        fun _ : Unit => p)
      (extensionPattern (obsTensor (records F addr) y μ) μ (obsPattern (records F addr) y μ)
        (guard F v C) fun _ : Unit => p) p (guard F v C) := by
  have hk : KnowsAt (obsTensor (records F addr) y μ) (obsPattern (records F addr) y μ) p
      (guard F v C) := guard_known hv hC
  refine ⟨WeightedPlacedTensor.Img.ex_le Φ
    ((isPatternTensor_ext _ _).img isPatternTensor_obs ?_ fun s => (tot_ext _ _ s).le) hG,
    hk.ext _ _⟩
  rintro (w | _)
  · exact knowsAt_leg w
  · exact hk

end Transform

/-! ## 4. Fixtures from the paper -/

def D_ (v : Addr) : Move := .split .D v
def T_ (v : Addr) : Move := .split .T v
def B_ (o : Addr) (E : List Addr) : Move := .bond ⟨some o, E⟩
def R_ (v : Addr) (C : List Addr) : Move := .ret v C

/-- §04: producer 0, owners 1 and 2. -/
def held2 : Forest := exec (seeds 3) [D_ 0, B_ 1 [3], B_ 2 [4]]
def held1 : Forest := exec held2 [D_ 1, R_ 1 [5, 6]]
def released : Forest := exec held1 [D_ 2, R_ 2 [7, 8]]

theorem fixture_bonds :
    legal (seeds 3) [D_ 0, B_ 1 [3], B_ 2 [4], D_ 1, R_ 1 [5, 6], D_ 2, R_ 2 [7, 8], R_ 0 [3, 4]] = true ∧
    enabled held2 0 [3, 4] = false ∧ enabled held1 0 [3, 4] = false ∧
    enabled released 0 [3] = false ∧ enabled released 0 [3, 4] = true ∧
    exec released [R_ 0 [3, 4]] = ⟨[0, 2, 1], [], [], 9⟩ := by decide

/-- §03: the two products with six leaves. -/
def prod23 : Forest := exec (seeds 1) [D_ 0, T_ 1, T_ 2]
def prod32 : Forest := exec (seeds 1) [T_ 0, D_ 1, D_ 2, D_ 3]

theorem fixture_products :
    count prod23 = 6 ∧ count prod32 = 6 ∧
    enabled prod23 0 [1, 2] = false ∧ enabled prod32 0 [1, 2, 3] = false ∧
    legal prod23 [R_ 2 [6, 7, 8], R_ 1 [3, 4, 5], R_ 0 [1, 2]] = true ∧
    legal prod32 [R_ 3 [8, 9], R_ 2 [6, 7], R_ 1 [4, 5], R_ 0 [1, 2, 3]] = true := by decide

/-- The hypotheses of guard_known_iff are met by a fixture from the paper. -/
theorem fixture_guard_known_iff (y : Option (Fin 2) → E2) (p : E2) :
    Seen (records (holdFamily released [3, 4]) (holdAddr 0 [3, 4])) y p
      (guard (holdFamily released [3, 4]) 0 [3, 4]) ↔ ∀ i : Fin 2, y (some i) = p :=
  guard_known_iff (C := [3, 4]) (by decide) (by decide) (by decide) y p

def pick {α : Type} (a b : α) : Bool → α := fun s => if s then a else b

/-- §04, §A.5: the count does not know whether Return is enabled. -/
theorem count_not_knows_guard :
    ¬ SeenBy (fun s => count (pick held1 released s)) (guard (pick held1 released) 0 [3, 4]) :=
  not_seenBy true false rfl (by decide)

/-- §03: the count does not know the receipts. -/
theorem count_not_knows_receipts :
    ¬ SeenBy (fun s => count (pick prod23 prod32 s)) (fun s => (pick prod23 prod32 s).fans) :=
  not_seenBy true false rfl (by decide)

/-- §A.5: the bare word DT does not know the state it leads to. -/
theorem bare_word_not_knows_state :
    ¬ SeenBy (fun s => (pick [D_ 0, T_ 1] [D_ 0, T_ 2] s).map Move.kind)
      (fun s => exec (seeds 1) (pick [D_ 0, T_ 1] [D_ 0, T_ 2] s)) :=
  not_seenBy true false rfl (by decide)

/-- §A.5: the state does not know its history, since a repeated bond changes nothing. -/
theorem state_not_knows_history :
    ¬ SeenBy (fun s => exec (seeds 3) (pick [D_ 0, B_ 1 [3]] [D_ 0, B_ 1 [3], B_ 1 [3]] s))
      (pick [D_ 0, B_ 1 [3]] [D_ 0, B_ 1 [3], B_ 1 [3]]) :=
  not_seenBy true false rfl (by decide)

/-- The addressed history does know the guard of the state it reaches. -/
theorem history_knows_guard {S : Type} [Fintype S] (f : Forest) (H : S → List Move)
    (v : Addr) (C : List Addr) :
    SeenBy H (guard (fun s => exec f (H s)) v C) :=
  seenBy_iff.2 fun _ _ he => congrArg (fun m => enabled (exec f m) v C) he

/-- The readout bridge restated with KnowsAt: on any finite family of gfy wire histories,
a point holding the trajectory knows every readout. -/
theorem trajectory_knows_readout {S M : Type} [Fintype S] (H : S → ReadoutHistoryBridge.History)
    (q : ReadoutHistoryBridge.Readout M) :
    SeenBy (fun s => ReadoutHistoryBridge.forwardTrajectory (H s)) (fun s => q (H s)) :=
  seenBy_iff.2 fun _ _ he => ReadoutHistoryBridge.readout_factorsThrough_trajectory q he

/-- And a point holding gfy's count vector does not know the history. -/
theorem countVec_not_knows_history :
    ¬ SeenBy (fun s => ReadoutHistoryBridge.countVec
        (pick ReadoutHistoryBridge.wLeft ReadoutHistoryBridge.wRight s))
      (pick ReadoutHistoryBridge.wLeft ReadoutHistoryBridge.wRight) :=
  not_seenBy true false (by decide) (by decide)


/-! ## 5. Generalizing the exact characterization -/

/-- Two distinct points of the plane, used only for counterexamples. -/
noncomputable def pt (b : Bool) : E2 := if b then 0 else EuclideanSpace.single 0 1

theorem pt_ne : pt false ≠ pt true := by
  intro h
  have := congrArg (fun x : E2 => x 0) h
  simp [pt] at this

section General
variable {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
  {F : S → Forest} {addr : V → Addr} {y : V → E2} {p : E2} {v : Addr} {C : List Addr}

/-- The family separates c: two scenarios agree on every observed record except c's and
disagree on the guard. -/
def Separates (F : S → Forest) (addr : V → Addr) (v : Addr) (C : List Addr) (c : Addr) : Prop :=
  ∃ s t, (∀ w, addr w ≠ c → recAt (F s) (addr w) = recAt (F t) (addr w)) ∧
    guard F v C s ≠ guard F v C t

/-- The records of the addresses in K determine the guard across the family. -/
def Determines (F : S → Forest) (v : Addr) (C : List Addr) (K : Addr → Prop) : Prop :=
  ∀ s t, (∀ c, K c → recAt (F s) c = recAt (F t) c) → guard F v C s = guard F v C t

/-- Exact characterization for every family, with no hypotheses: p knows the guard iff
every pair of scenarios with different guards differs at some record placed at p. -/
theorem guard_known_iff_hits :
    Seen (records F addr) y p (guard F v C) ↔
      ∀ s t, guard F v C s = true → guard F v C t = false →
        ∃ c, At addr y p c ∧ recAt (F s) c ≠ recAt (F t) c := by
  rw [seen_iff]
  constructor
  · intro hk s t hs ht
    by_contra hn
    have := hk s t fun w hw => by
      by_contra hd
      exact hn ⟨addr w, ⟨w, rfl, hw⟩, hd⟩
    rw [hs, ht] at this
    exact Bool.noConfusion this
  · intro h s t he
    have key : ∀ s t, (∀ w, y w = p → records F addr w s = records F addr w t) →
        guard F v C s = true → guard F v C t = false → False := by
      intro s t he hs ht
      obtain ⟨_, ⟨w, rfl, hw⟩, hd⟩ := h s t hs ht
      exact hd (he w hw)
    cases hs : guard F v C s <;> cases ht : guard F v C t
    · rfl
    · exact (key t s (fun w hw => (he w hw).symm) ht hs).elim
    · exact (key s t he hs ht).elim
    · rfl

theorem guard_known_of_determines {K : Addr → Prop} (hK : Determines F v C K)
    (hat : ∀ c, K c → At addr y p c) : Seen (records F addr) y p (guard F v C) :=
  seen_iff.2 fun s t he => hK s t fun c hc => by
    obtain ⟨w, rfl, hw⟩ := hat c hc
    exact he w hw

theorem at_of_separates {c : Addr} (hsep : Separates F addr v C c)
    (hk : Seen (records F addr) y p (guard F v C)) : At addr y p c := by
  obtain ⟨s, t, hsame, hne⟩ := hsep
  exact at_of_guard_known hk hsame hne

omit [Fintype S] in
/-- The source together with its exits always determines the guard. -/
theorem determines_fan : Determines F v C fun c => c = v ∨ c ∈ C := fun _ _ h =>
  enabled_congr (h v (Or.inl rfl)) fun c hc => h c (Or.inr hc)

/-- Main generalized theorem. For any family, any legs and any placement: if the records
in K determine the guard and the family separates each address in K, then p knows the
guard exactly when every address in K has a record at p. -/
theorem guard_known_iff_of_separates {K : Addr → Prop} (hK : Determines F v C K)
    (hsep : ∀ c, K c → Separates F addr v C c) :
    Seen (records F addr) y p (guard F v C) ↔ ∀ c, K c → At addr y p c :=
  ⟨fun hk c hc => at_of_separates (hsep c hc) hk, guard_known_of_determines hK⟩

/-- The requested form: any family in which each exit is separated and the exits'
records determine the guard. -/
theorem guard_known_iff_exits (hK : Determines F v C (· ∈ C))
    (hsep : ∀ c ∈ C, Separates F addr v C c) :
    Seen (records F addr) y p (guard F v C) ↔ ∀ c ∈ C, At addr y p c :=
  guard_known_iff_of_separates hK hsep

omit [Fintype S] in
/-- A constant receipt at the source is enough for the exits to determine the guard. -/
theorem determines_exits_of_receipt (hr : ∀ s t, receipt (F s) v = receipt (F t) v) :
    Determines F v C (· ∈ C) := fun s t h => enabled_congr_receipt (hr s t) h

/-- If two separated addresses sit at different points, no point knows the guard. -/
theorem no_point_knows_of_separates {c d : Addr} (hc : Separates F addr v C c)
    (hd : Separates F addr v C d) (hdisj : ∀ q, At addr y q c → ¬ At addr y q d) (q : E2) :
    ¬ Seen (records F addr) y q (guard F v C) :=
  fun hk => hdisj q (at_of_separates hc hk) (at_of_separates hd hk)

end General

/-! ### Every combination of held exits -/

/-- Hold every exit c of C for which m c is true. -/
def holdAll (f : Forest) (C : List Addr) (m : Addr → Bool) : Forest :=
  { f with bonds := (C.filter m).map (fun c => (⟨none, [c]⟩ : Bond)) ++ f.bonds }

theorem recAt_holdAll_congr (f : Forest) (C : List Addr) {m m' : Addr → Bool} {d : Addr}
    (h : d ∈ C → m d = m' d) : recAt (holdAll f C m) d = recAt (holdAll f C m') d := by
  have key : ∀ m : Addr → Bool, ((C.filter m).map (fun c => (⟨none, [c]⟩ : Bond))).filter
      (fun b => mem d b.ends) = ((C.filter fun c => (decide (d ∈ C) && m d) && decide (c = d)).map
        fun c => (⟨none, [c]⟩ : Bond)) := by
    intro m
    rw [List.filter_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro c hc
    by_cases hcd : c = d
    · subst hcd; simp [mem, hc]
    · have : d ≠ c := fun e => hcd e.symm
      simp [mem, hcd, this]
  simp only [recAt, holdAll, List.filter_append, key]
  by_cases hd : d ∈ C
  · simp [h hd]; rfl
  · simp [hd]; rfl

theorem enabled_holdAll_iff {f : Forest} {v : Addr} {C : List Addr} (h : enabled f v C = true)
    (m : Addr → Bool) : enabled (holdAll f C m) v C = true ↔ ∀ c ∈ C, m c = false := by
  obtain ⟨D, hr, hCD, ht, hb⟩ := enabled_iff.1 h
  rw [enabled_iff]
  constructor
  · rintro ⟨D', hr', hCD', -, hb'⟩ c hc
    by_contra hm
    have hmem : (⟨none, [c]⟩ : Bond) ∈ (holdAll f C m).bonds := by
      simp only [holdAll, List.mem_append, List.mem_map, List.mem_filter]
      exact Or.inl ⟨c, ⟨hc, by simpa using hm⟩, rfl⟩
    rcases hb' _ hmem with h1 | h1
    · simp at h1
    · exact h1 c ((hCD' c).1 hc) (by simp)
  · intro hm
    refine ⟨D, hr, hCD, ht, fun b hbm => ?_⟩
    simp only [holdAll, List.mem_append, List.mem_map, List.mem_filter] at hbm
    rcases hbm with ⟨c, ⟨hc, hmc⟩, rfl⟩ | hbm
    · rw [hm c hc] at hmc; simp at hmc
    · exact hb b hbm

/-- The family of all subsets of held exits. -/
def cubeFamily (f : Forest) (C : List Addr) (m : Fin C.length → Bool) : Forest :=
  holdAll f C fun c => decide (∃ i : Fin C.length, C[i] = c ∧ m i = true)

/-- Instance: when any subset of the exits may be held, p knows the guard exactly when
every exit's record sits at p. -/
theorem cube_guard_known_iff {f : Forest} {v : Addr} {C : List Addr} (h : enabled f v C = true)
    (y : Option (Fin C.length) → E2) (p : E2) :
    Seen (records (cubeFamily f C) (holdAddr v C)) y p (guard (cubeFamily f C) v C) ↔
      ∀ c ∈ C, At (holdAddr v C) y p c := by
  refine guard_known_iff_exits (determines_exits_of_receipt fun _ _ => rfl) fun c hc => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  refine ⟨fun _ => false, fun j => decide (j = ⟨i, hi⟩), fun w hw => ?_, ?_⟩
  · apply recAt_holdAll_congr
    intro _
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.false_eq_true, and_false, exists_false, false_iff]
    rintro ⟨j, hj, hji⟩
    subst hji
    exact hw hj.symm
  · change enabled (holdAll f C _) v C ≠ enabled (holdAll f C _) v C
    rw [(enabled_holdAll_iff h _).2 (by simp)]
    intro he
    have := (enabled_holdAll_iff h _).1 he.symm _ hc
    simp only [decide_eq_false_iff_not] at this
    exact this ⟨⟨i, hi⟩, rfl, by simp⟩

/-- The original one-hold characterization follows from the general theorem. -/
theorem hold_guard_known_iff_general {f : Forest} {v : Addr} {C : List Addr}
    (h : enabled f v C = true) (y : Option (Fin C.length) → E2) (p : E2) :
    Seen (records (holdFamily f C) (holdAddr v C)) y p (guard (holdFamily f C) v C) ↔
      ∀ c ∈ C, At (holdAddr v C) y p c := by
  refine guard_known_iff_exits (determines_exits_of_receipt ?_) fun c hc => ?_
  · rintro (_ | _) (_ | _) <;> rfl
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    refine ⟨none, some ⟨i, hi⟩, fun w hw => (recAt_hold_ne f hw).symm, ?_⟩
    change enabled f v C ≠ enabled (hold f C[i]) v C
    rw [h, enabled_hold h hc]
    simp

/-! ### Counterexamples to a hypothesis-free version -/

/-- Four reachable forests from seeds 0, 1. In the first three, {2, 3} are children of 0
(free, 2 held, 3 held); in the fourth the same addresses are children of 1. -/
def crossBase : Forest := exec (seeds 2) [D_ 0]
def crossOther : Forest := exec (seeds 2) [D_ 1]
def crossFamily : Fin 4 → Forest
  | 0 => crossBase
  | 1 => hold crossBase 2
  | 2 => hold crossBase 3
  | 3 => crossOther

/-- Counterexample: each exit is separated, yet a point holding both exits' records does
not know the guard, because the source's receipt varies across histories. -/
theorem exits_separated_not_sufficient :
    (∀ c ∈ [2, 3], Separates crossFamily (holdAddr 0 [2, 3]) 0 [2, 3] c) ∧
    (∀ c ∈ [2, 3], At (holdAddr 0 [2, 3]) (fun w => pt w.isSome) (pt true) c) ∧
    ¬ Seen (records crossFamily (holdAddr 0 [2, 3])) (fun w => pt w.isSome) (pt true)
      (guard crossFamily 0 [2, 3]) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun hk => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, 1, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨some ⟨0, by decide⟩, rfl, rfl⟩
    · exact ⟨some ⟨1, by decide⟩, rfl, rfl⟩
  · have := seen_iff.1 hk 0 3 fun w hw => by
      rcases w with _ | i
      · exact absurd hw pt_ne
      · exact (by decide : ∀ i : Fin 2, records crossFamily (holdAddr 0 [2, 3]) (some i) 0 =
          records crossFamily (holdAddr 0 [2, 3]) (some i) 3) i
    exact absurd this (by decide)

/-- Adding the source to K repairs it: exactly the source and both exits are needed. -/
theorem cross_guard_known_iff (y : Option (Fin 2) → E2) (p : E2) :
    Seen (records crossFamily (holdAddr 0 [2, 3])) y p (guard crossFamily 0 [2, 3]) ↔
      ∀ c, (c = 0 ∨ c ∈ [2, 3]) → At (holdAddr 0 [2, 3]) y p c := by
  refine guard_known_iff_of_separates determines_fan fun c hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨0, 3, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide⟩

/-- One foreign bond over both exits at once. -/
def sharedFamily : Bool → Forest := pick { crossBase with bonds := [⟨none, [2, 3]⟩] } crossBase

/-- Counterexample to necessity without separation: with one shared bond neither exit is
separated, and a point holding only exit 2 knows the guard. -/
theorem shared_hold_one_suffices :
    (∀ c ∈ [2, 3], ¬ Separates sharedFamily (holdAddr 0 [2, 3]) 0 [2, 3] c) ∧
    Seen (records sharedFamily (holdAddr 0 [2, 3])) (fun w => pt (decide (holdAddr 0 [2, 3] w = 2)))
      (pt true) (guard sharedFamily 0 [2, 3]) ∧
    ¬ At (holdAddr 0 [2, 3]) (fun w => pt (decide (holdAddr 0 [2, 3] w = 2))) (pt true) 3 := by
  refine ⟨fun c hc ⟨s, t, hs, hn⟩ => ?_, seen_iff.2 fun s t he => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have := hs (some ⟨1, by decide⟩) (by decide)
      cases s <;> cases t <;> revert this hn <;> decide
    · have := hs (some ⟨0, by decide⟩) (by decide)
      cases s <;> cases t <;> revert this hn <;> decide
  · have := he (some ⟨0, by decide⟩) rfl
    cases s <;> cases t <;> revert this <;> decide
  · rintro ⟨w, hw, hy⟩
    simp only [hw] at hy
    exact pt_ne hy


/-! ## 6. A more faithful live-graph model -/

/-! ### One active receipt per source -/

/-- At most one active receipt per source. The paper speaks of "the full stored cohort
at v" (§03) and indexes the cohort C_v by its source (§01). -/
def OneReceipt (f : Forest) : Prop := (f.fans.map Prod.fst).Nodup

theorem lookup_eq_some_mem {v : Addr} {D : List Addr} :
    ∀ {L : List (Addr × List Addr)}, lookup v L = some D → (v, D) ∈ L
  | [], h => by simp [lookup] at h
  | (u, E) :: rest, h => by
    simp only [lookup] at h
    split_ifs at h with hu
    · subst hu; cases h; simp
    · exact List.mem_cons_of_mem _ (lookup_eq_some_mem h)

theorem lookup_eq_none_iff {v : Addr} :
    ∀ {L : List (Addr × List Addr)}, lookup v L = none ↔ ∀ r ∈ L, r.1 ≠ v
  | [] => by simp [lookup]
  | (u, E) :: rest => by
    by_cases hu : u = v
    · simp [lookup, hu]
    · simp [lookup, hu, lookup_eq_none_iff]

theorem lookup_of_mem {v : Addr} {D : List Addr} :
    ∀ {L : List (Addr × List Addr)}, (L.map Prod.fst).Nodup → (v, D) ∈ L → lookup v L = some D
  | [], _, h => by simp at h
  | (u, E) :: rest, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [lookup]
    · have hu : u ≠ v := fun e => hn.1 (e ▸ List.mem_map.2 ⟨(v, D), h, rfl⟩)
      simp only [lookup, hu, ite_false]
      exact lookup_of_mem hn.2 h

/-- With one receipt per source, the receipt read is exactly the one stored. -/
theorem receipt_iff_mem {f : Forest} (h : OneReceipt f) {v : Addr} {D : List Addr} :
    receipt f v = some D ↔ (v, D) ∈ f.fans :=
  ⟨lookup_eq_some_mem, lookup_of_mem h⟩

/-- Invariants of every reachable forest. -/
structure WF (f : Forest) : Prop where
  live_nodup : f.live.Nodup
  one_receipt : OneReceipt f
  src_closed : ∀ r ∈ f.fans, r.1 ∉ f.live
  live_lt : ∀ c ∈ f.live, c < f.next
  src_lt : ∀ r ∈ f.fans, r.1 < f.next
  fan_shape : ∀ r ∈ f.fans, r.2.Nodup ∧ (r.2.length = 2 ∨ r.2.length = 3)
  child_gt : ∀ r ∈ f.fans, ∀ c ∈ r.2, r.1 < c ∧ c < f.next
  child_present : ∀ r ∈ f.fans, ∀ c ∈ r.2, c ∈ f.live ∨ ∃ r' ∈ f.fans, r'.1 = c
  one_parent : ∀ r ∈ f.fans, ∀ r' ∈ f.fans, ∀ c, c ∈ r.2 → c ∈ r'.2 → r.1 = r'.1

theorem mem_fresh {n k c : ℕ} : c ∈ fresh n k ↔ n ≤ c ∧ c < n + k := by
  simp only [fresh, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; (dsimp only [Addr] at *; omega)
  · rintro ⟨h1, h2⟩; exact ⟨c - n, by omega, by omega⟩

theorem wf_seeds (k : ℕ) : WF (seeds k) where
  live_nodup := List.nodup_range
  one_receipt := List.nodup_nil
  src_closed := by simp [seeds]
  live_lt := fun c hc => List.mem_range.1 hc
  src_lt := by simp [seeds]
  fan_shape := by simp [seeds]
  child_gt := by simp [seeds]
  child_present := by simp [seeds]
  one_parent := by simp [seeds]

theorem wf_splitAt {f : Forest} (h : WF f) (s : Split) {v : Addr} (hv : v ∈ f.live) :
    WF (splitAt f s v) := by
  have hvn : v < f.next := h.live_lt v hv
  have hnd : (fresh f.next (arity s)).Nodup :=
    List.nodup_range.map (add_right_injective f.next)
  have hlive : ∀ c, c ∈ (splitAt f s v).live ↔ (c ≠ v ∧ c ∈ f.live) ∨ c ∈ fresh f.next (arity s) := by
    intro c
    simp only [splitAt, List.mem_append, h.live_nodup.mem_erase_iff]
  have hfans : ∀ r, r ∈ (splitAt f s v).fans ↔ r = (v, fresh f.next (arity s)) ∨ r ∈ f.fans :=
    fun r => List.mem_cons
  have hnext : (splitAt f s v).next = f.next + arity s := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨h.live_nodup.erase v, hnd, ?_⟩
    rintro a ha b hb rfl
    have := h.live_lt a (List.mem_of_mem_erase ha)
    have := (mem_fresh.1 hb).1
    (dsimp only [Addr] at *; omega)
  · change ((v :: f.fans.map Prod.fst)).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, h.one_receipt⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
    exact h.src_closed r hr hv
  · intro r hr hc
    rw [hlive] at hc
    rcases (hfans r).1 hr with rfl | hr
    · rcases hc with ⟨hc, -⟩ | hc
      · exact hc rfl
      · have := (mem_fresh.1 hc).1; dsimp at this; (dsimp only [Addr] at *; omega)
    · rcases hc with ⟨-, hc⟩ | hc
      · exact h.src_closed r hr hc
      · have := (mem_fresh.1 hc).1; have := h.src_lt r hr; (dsimp only [Addr] at *; omega)
  · intro c hc
    rw [hnext]
    rcases (hlive c).1 hc with ⟨-, hc⟩ | hc
    · have := h.live_lt c hc; (dsimp only [Addr] at *; omega)
    · exact (mem_fresh.1 hc).2
  · intro r hr
    rw [hnext]
    rcases (hfans r).1 hr with rfl | hr
    · dsimp; (dsimp only [Addr] at *; omega)
    · have := h.src_lt r hr; (dsimp only [Addr] at *; omega)
  · intro r hr
    rcases (hfans r).1 hr with rfl | hr
    · refine ⟨hnd, ?_⟩
      cases s <;> simp [fresh, arity]
    · exact h.fan_shape r hr
  · intro r hr c hc
    rw [hnext]
    rcases (hfans r).1 hr with rfl | hr
    · have := mem_fresh.1 hc; dsimp; (dsimp only [Addr] at *; omega)
    · have := h.child_gt r hr c hc; (dsimp only [Addr] at *; omega)
  · intro r hr c hc
    rcases (hfans r).1 hr with rfl | hr
    · exact Or.inl ((hlive c).2 (Or.inr hc))
    · by_cases hcv : c = v
      · exact Or.inr ⟨(v, fresh f.next (arity s)), List.mem_cons_self, hcv.symm⟩
      · rcases h.child_present r hr c hc with hc' | ⟨r', hr', e⟩
        · exact Or.inl ((hlive c).2 (Or.inl ⟨hcv, hc'⟩))
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', e⟩
  · intro r hr r' hr' c hc hc'
    rcases (hfans r).1 hr with rfl | hr <;> rcases (hfans r').1 hr' with rfl | hr'
    · rfl
    · have := (mem_fresh.1 hc).1; have := (h.child_gt r' hr' c hc').2; (dsimp only [Addr] at *; omega)
    · have := (mem_fresh.1 hc').1; have := (h.child_gt r hr c hc).2; (dsimp only [Addr] at *; omega)
    · exact h.one_parent r hr r' hr' c hc hc'

theorem mem_closeAt_live {f : Forest} {v c : Addr} {D : List Addr} :
    c ∈ (closeAt f v D).live ↔ c = v ∨ (c ∈ f.live ∧ c ∉ D) := by
  simp [closeAt, mem]

theorem mem_closeAt_fans {f : Forest} {v : Addr} {D : List Addr} {r : Addr × List Addr} :
    r ∈ (closeAt f v D).fans ↔ r ∈ f.fans ∧ r.1 ≠ v := by
  simp [closeAt]

theorem mem_closeAt_bonds {f : Forest} {v : Addr} {D : List Addr} {b : Bond} :
    b ∈ (closeAt f v D).bonds ↔ b ∈ f.bonds ∧ b.owner ≠ some v := by
  simp [closeAt]

theorem wf_closeAt {f : Forest} (h : WF f) {v : Addr} {D : List Addr}
    (hD : (v, D) ∈ f.fans) (ht : ∀ c ∈ D, c ∈ f.live) : WF (closeAt f v D) := by
  have hv : v ∉ f.live := h.src_closed _ hD
  have hvD : v ∉ D := fun hc => hv (ht v hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_cons.2 ⟨fun hc => hv (List.mem_filter.1 hc).1, h.live_nodup.filter _⟩
  · exact h.one_receipt.sublist ((List.filter_sublist).map _)
  · intro r hr hc
    obtain ⟨hr, hrv⟩ := mem_closeAt_fans.1 hr
    rcases mem_closeAt_live.1 hc with e | ⟨hc, -⟩
    · exact hrv e
    · exact h.src_closed r hr hc
  · intro c hc
    rcases mem_closeAt_live.1 hc with rfl | ⟨hc, -⟩
    · exact h.src_lt _ hD
    · exact h.live_lt c hc
  · exact fun r hr => h.src_lt r (mem_closeAt_fans.1 hr).1
  · exact fun r hr => h.fan_shape r (mem_closeAt_fans.1 hr).1
  · exact fun r hr => h.child_gt r (mem_closeAt_fans.1 hr).1
  · intro r hr c hc
    obtain ⟨hr, hrv⟩ := mem_closeAt_fans.1 hr
    by_cases hcv : c = v
    · exact Or.inl (mem_closeAt_live.2 (Or.inl hcv))
    · rcases h.child_present r hr c hc with hc' | ⟨r', hr', e⟩
      · exact Or.inl (mem_closeAt_live.2 (Or.inr ⟨hc', fun hcD => hrv (h.one_parent r hr _ hD c hc hcD)⟩))
      · exact Or.inr ⟨r', mem_closeAt_fans.2 ⟨hr', e ▸ hcv⟩, e⟩
  · exact fun r hr r' hr' => h.one_parent r (mem_closeAt_fans.1 hr).1 r' (mem_closeAt_fans.1 hr').1

/-- Inversion of an accepted move. -/
theorem step_cases {f g : Forest} {m : Move} (hs : step f m = some g) :
    (∃ s v, m = .split s v ∧ v ∈ f.live ∧ g = splitAt f s v) ∨
    (∃ b, m = .bond b ∧ g.live = f.live ∧ g.fans = f.fans ∧ g.next = f.next) ∨
    (∃ v C D, m = .ret v C ∧ enabled f v C = true ∧ receipt f v = some D ∧ g = closeAt f v D) := by
  cases m with
  | split s v =>
    simp only [step] at hs
    split_ifs at hs with hv
    cases hs
    exact Or.inl ⟨s, v, rfl, of_decide_eq_true hv, rfl⟩
  | bond b =>
    simp only [step] at hs
    split_ifs at hs
    · cases hs; exact Or.inr (Or.inl ⟨b, rfl, rfl, rfl, rfl⟩)
    · cases hs; exact Or.inr (Or.inl ⟨b, rfl, rfl, rfl, rfl⟩)
  | ret v C =>
    simp only [step] at hs
    split_ifs at hs with he
    obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 hs
    exact Or.inr (Or.inr ⟨v, C, D, rfl, he, hD, rfl⟩)

theorem wf_step {f g : Forest} {m : Move} (h : WF f) (hs : step f m = some g) : WF g := by
  rcases step_cases hs with ⟨s, v, -, hv, rfl⟩ | ⟨b, -, h1, h2, h3⟩ | ⟨v, C, D, -, he, hD, rfl⟩
  · exact wf_splitAt h s hv
  · obtain ⟨l, F, B, n⟩ := g
    dsimp at h1 h2 h3
    subst h1 h2 h3
    exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩
  · obtain ⟨D', hD', -, ht, -⟩ := enabled_iff.1 he
    rw [hD] at hD'
    cases hD'
    exact wf_closeAt h (lookup_eq_some_mem hD) ht

theorem wf_exec {f : Forest} (h : WF f) (ms : List Move) : WF (exec f ms) := by
  induction ms generalizing f with
  | nil => exact h
  | cons m ms ih =>
    apply ih
    cases hs : step f m with
    | none => exact h
    | some g => exact wf_step h hs

/-- Every forest reached from the seeds has one receipt per source, so reading "the first"
receipt never discards another. -/
theorem oneReceipt_exec (k : ℕ) (ms : List Move) : OneReceipt (exec (seeds k) ms) :=
  (wf_exec (wf_seeds k) ms).one_receipt

/-- The side conditions of guard_known_iff and no_point_knows_of_spread hold for every stored
cohort in a reachable forest. -/
theorem wf_guard_hyps {f : Forest} (h : WF f) {v : Addr} {C D : List Addr}
    (hr : receipt f v = some D) (hC : C = D) :
    C.Nodup ∧ v ∉ C ∧ 2 ≤ C.length := by
  subst hC
  have hm := lookup_eq_some_mem hr
  obtain ⟨hnd, hl⟩ := h.fan_shape _ hm
  exact ⟨hnd, fun hc => lt_irrefl v (h.child_gt _ hm v hc).1, by dsimp at hl; (dsimp only [Addr] at *; omega)⟩

/-- §01: Return deletes the cohort and the owner's bonds and restores the source as a leaf. -/
theorem closeAt_spec {f : Forest} (v : Addr) (D : List Addr) :
    v ∈ (closeAt f v D).live ∧ (∀ c ∈ D, c ≠ v → c ∉ (closeAt f v D).live) ∧
    (∀ r ∈ (closeAt f v D).fans, r.1 ≠ v) ∧ (∀ b ∈ (closeAt f v D).bonds, b.owner ≠ some v) ∧
    (closeAt f v D).next = f.next :=
  ⟨List.mem_cons_self, fun _ hc hne hm => (mem_closeAt_live.1 hm).elim hne fun h => h.2 hc,
    fun _ hr => (mem_closeAt_fans.1 hr).2, fun _ hb => (mem_closeAt_bonds.1 hb).2, rfl⟩

/-- §06: the allocator is never rewound. -/
theorem next_le_step {f g : Forest} {m : Move} (hs : step f m = some g) : f.next ≤ g.next := by
  rcases step_cases hs with ⟨s, v, -, -, rfl⟩ | ⟨b, -, -, -, h3⟩ | ⟨v, C, D, -, -, -, rfl⟩
  · exact Nat.le_add_right _ _
  · exact h3.ge
  · exact le_rfl


/-! ### B -/

theorem sameBond_iff {b b' : Bond} :
    sameBond b b' = true ↔ b.owner = b'.owner ∧ ∀ c, c ∈ b.ends ↔ c ∈ b'.ends := by
  simp [sameBond, sameSet_iff]

theorem step_bond_iff {f : Forest} {b : Bond} :
    (step f (.bond b)).isSome = true ↔
      b.ends ≠ [] ∧ (∀ c ∈ b.ends, c ∈ f.live) ∧ ∀ o, b.owner = some o → present f o = true := by
  obtain ⟨o, E⟩ := b
  cases o <;> simp [step, mem, and_assoc]

/-- §A.5: B is idempotent, here up to the order in which endpoints are listed. -/
theorem bond_idempotent {f : Forest} {b b' : Bond} (hb' : b' ∈ f.bonds)
    (hsame : sameBond b b' = true) (hok : (step f (.bond b)).isSome = true) :
    step f (.bond b) = some f := by
  have hany : f.bonds.any (sameBond b) = true := List.any_eq_true.2 ⟨b', hb', hsame⟩
  simp only [step, hany, ite_true] at hok ⊢
  split_ifs at hok ⊢ <;> simp_all

/-- §07, §11, §A.6: bonds never prevent a split at a terminal occurrence. -/
theorem split_ignores_bonds (f : Forest) (B : List Bond) (s : Split) (v : Addr) :
    (step { f with bonds := B } (.split s v)).isSome = (step f (.split s v)).isSome := by
  simp only [step]
  split_ifs <;> rfl

/-! ### Recorded refusals (§A.1) -/

/-- Why a move was refused. The Return reasons are the ones the paper names in §03, §04,
§A.5 and §A.6. -/
inductive Refusal where
  | notTerminal (v : Addr)
  | emptyBond
  | deadEndpoint (c : Addr)
  | absentOwner (o : Addr)
  | noReceipt (v : Addr)
  | wrongCohort (v : Addr)
  | childNotTerminal (c : Addr)
  | held (owner : Option Addr)
  deriving DecidableEq, Repr

/-- The first failing check of R(v; C): receipt, cohort, terminality, then bonds. -/
def returnRefusal (f : Forest) (v : Addr) (C : List Addr) : Option Refusal :=
  match receipt f v with
  | none => some (.noReceipt v)
  | some D =>
    if sameSet C D then
      match D.find? (fun c => !mem c f.live) with
      | some c => some (.childNotTerminal c)
      | none => (f.bonds.find? (fun b => !bondOK v D b)).map fun b => .held b.owner
    else some (.wrongCohort v)

def refusal (f : Forest) : Move → Option Refusal
  | .split _ v => if mem v f.live then none else some (.notTerminal v)
  | .bond b =>
    if b.ends.isEmpty then some .emptyBond
    else match b.ends.find? (fun c => !mem c f.live) with
      | some c => some (.deadEndpoint c)
      | none => match b.owner with
        | some o => if present f o then none else some (.absentOwner o)
        | none => none
  | .ret v C => returnRefusal f v C

theorem returnRefusal_eq_none_iff (f : Forest) (v : Addr) (C : List Addr) :
    returnRefusal f v C = none ↔ enabled f v C = true := by
  unfold returnRefusal enabled
  cases receipt f v with
  | none => simp
  | some D =>
    simp only
    cases sameSet C D
    · simp
    · simp only [ite_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      cases hc : D.find? (fun c => !mem c f.live) with
      | some c =>
        have h1 := List.find?_some hc
        have h2 := List.mem_of_find?_eq_some hc
        simp only [reduceCtorEq, false_iff, not_and]
        intro h
        exact absurd (h c h2) (by simpa using h1)
      | none =>
        rw [List.find?_eq_none] at hc
        simp only [Option.map_eq_none_iff, List.find?_eq_none]
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hc ⊢
        exact (and_iff_right hc).symm

theorem refusal_eq_none_iff (f : Forest) (m : Move) :
    refusal f m = none ↔ (step f m).isSome = true := by
  cases m with
  | split s v => simp only [refusal, step]; split_ifs <;> simp
  | bond b =>
    rw [step_bond_iff]
    obtain ⟨o, E⟩ := b
    simp only [refusal]
    by_cases hE : E = []
    · simp [hE]
    · simp only [List.isEmpty_iff, hE, ite_false, ne_eq, not_false_eq_true, true_and]
      cases hc : E.find? (fun c => !mem c f.live) with
      | some c =>
        have h1 := List.find?_some hc
        have h2 := List.mem_of_find?_eq_some hc
        simp only [mem, Bool.not_eq_true', decide_eq_false_iff_not] at h1
        simp only [reduceCtorEq, false_iff, not_and]
        exact fun h => absurd (h c h2) h1
      | none =>
        rw [List.find?_eq_none] at hc
        simp only [mem, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
        rw [and_iff_right hc]
        cases o with
        | none => simp
        | some o => simp only; split_ifs with ho <;> simp [ho]
  | ret v C =>
    simp only [refusal, step, returnRefusal_eq_none_iff]
    cases he : enabled f v C
    · simp
    · obtain ⟨D, hD, -⟩ := enabled_iff.1 he
      simp [hD]

/-- A refusal names a real obstruction: a reported hold is a foreign bond on the cohort. -/
theorem returnRefusal_held {f : Forest} {v : Addr} {C : List Addr} {o : Option Addr}
    (h : returnRefusal f v C = some (.held o)) :
    ∃ D, receipt f v = some D ∧ (∀ c ∈ D, c ∈ f.live) ∧
      ∃ b ∈ f.bonds, b.owner = o ∧ o ≠ some v ∧ ∃ c ∈ D, c ∈ b.ends := by
  unfold returnRefusal at h
  cases hr : receipt f v with
  | none => simp [hr] at h
  | some D =>
    simp only [hr] at h
    split_ifs at h
    swap
    · simp at h
    cases hc : D.find? (fun c => !mem c f.live) with
    | some c => simp [hc] at h
    | none =>
      simp only [hc, Option.map_eq_some_iff, Refusal.held.injEq] at h
      obtain ⟨b, hb, rfl⟩ := h
      have h1 := List.find?_some hb
      rw [List.find?_eq_none] at hc
      simp only [mem, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
      simp only [bondOK, mem, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
        List.all_eq_false, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h1
      exact ⟨D, rfl, hc, b, List.mem_of_find?_eq_some hb, rfl, h1⟩

/-- §A.1: a log of attempted moves with their outcome, kept outside the state. -/
def trace (f : Forest) : List Move → Forest × List (Move × Option Refusal)
  | [] => (f, [])
  | m :: ms =>
    let r := trace ((step f m).getD f) ms
    (r.1, (m, refusal f m) :: r.2)

theorem trace_fst (f : Forest) (ms : List Move) : (trace f ms).1 = exec f ms := by
  induction ms generalizing f with
  | nil => rfl
  | cons m ms ih => exact ih _

theorem trace_moves (f : Forest) (ms : List Move) : (trace f ms).2.map Prod.fst = ms := by
  induction ms generalizing f with
  | nil => rfl
  | cons m ms ih => simp [trace, ih]

/-- The refusals of §03 and §04, with their reasons. -/
theorem fixture_refusals :
    refusal held2 (R_ 0 [3, 4]) = some (.held (some 2)) ∧
    refusal held1 (R_ 0 [3, 4]) = some (.held (some 2)) ∧
    refusal released (R_ 0 [3]) = some (.wrongCohort 0) ∧
    refusal released (R_ 0 [3, 4]) = none ∧
    refusal released (R_ 1 [5, 6]) = some (.noReceipt 1) ∧
    refusal prod23 (R_ 0 [1, 2]) = some (.childNotTerminal 1) := by decide

/-- The guard bit does not determine why a return was refused. -/
theorem guard_not_knows_reason :
    ¬ SeenBy (guard (pick held1 released) 0 [3])
      (fun s => returnRefusal (pick held1 (seeds 3) s) 0 [3]) :=
  not_seenBy true false (by decide) (by decide)

/-! ### The state key (L, F, B) of §A.1 -/

/-- Extensional equality of live occurrences, receipts and bonds. The allocator and the
order of the lists are ignored (§01 "live restoration", §A.1, §A.5). -/
structure SameState (f g : Forest) : Prop where
  live : ∀ c, c ∈ f.live ↔ c ∈ g.live
  fans : ∀ v D, receipt f v = some D → ∃ E, receipt g v = some E ∧ ∀ c, c ∈ D ↔ c ∈ E
  fans' : ∀ v E, receipt g v = some E → ∃ D, receipt f v = some D ∧ ∀ c, c ∈ D ↔ c ∈ E
  bonds : ∀ b ∈ f.bonds, ∃ b' ∈ g.bonds, b.owner = b'.owner ∧ ∀ c, c ∈ b.ends ↔ c ∈ b'.ends
  bonds' : ∀ b' ∈ g.bonds, ∃ b ∈ f.bonds, b.owner = b'.owner ∧ ∀ c, c ∈ b.ends ↔ c ∈ b'.ends

theorem enabled_of_sameState {f g : Forest} (h : SameState f g) {v : Addr} {C : List Addr}
    (he : enabled f v C = true) : enabled g v C = true := by
  obtain ⟨D, hr, hCD, ht, hb⟩ := enabled_iff.1 he
  obtain ⟨E, hr', hDE⟩ := h.fans v D hr
  refine enabled_iff.2 ⟨E, hr', fun c => (hCD c).trans (hDE c),
    fun c hc => (h.live c).1 (ht c ((hDE c).2 hc)), fun b' hb' => ?_⟩
  obtain ⟨b, hbm, ho, hE⟩ := h.bonds' b' hb'
  rcases hb b hbm with h1 | h1
  · exact Or.inl (ho ▸ h1)
  · exact Or.inr fun c hc hcb => h1 c ((hDE c).2 hc) ((hE c).2 hcb)

/-- Forests with the same state key enable the same returns. -/
theorem SameState.enabled_eq {f g : Forest} (h : SameState f g) (v : Addr) (C : List Addr) :
    enabled f v C = enabled g v C := by
  rw [Bool.eq_iff_iff]
  refine ⟨enabled_of_sameState h, enabled_of_sameState ⟨fun c => (h.live c).symm, ?_, ?_, ?_, ?_⟩⟩
  · exact fun v E hE => (h.fans' v E hE).imp fun _ ⟨a, b⟩ => ⟨a, fun c => (b c).symm⟩
  · exact fun v D hD => (h.fans v D hD).imp fun _ ⟨a, b⟩ => ⟨a, fun c => (b c).symm⟩
  · exact fun b hb => (h.bonds' b hb).imp fun _ ⟨a, o, e⟩ => ⟨a, o.symm, fun c => (e c).symm⟩
  · exact fun b hb => (h.bonds b hb).imp fun _ ⟨a, o, e⟩ => ⟨a, o.symm, fun c => (e c).symm⟩

theorem receipt_closeAt_iff {f : Forest} (h : OneReceipt f) {v u : Addr} {D E : List Addr} :
    receipt (closeAt f v D) u = some E ↔ receipt f u = some E ∧ u ≠ v := by
  have h' : OneReceipt (closeAt f v D) := h.sublist ((List.filter_sublist).map _)
  rw [receipt_iff_mem h', receipt_iff_mem h, mem_closeAt_fans]

/-- §10: "Popping one adds no edges or blockers to the other." -/
theorem enabled_closeAt_other {f : Forest} (h : WF f) {v u : Addr} {C D C' : List Addr}
    (hvu : u ≠ v) (hr : receipt f v = some D) (he : enabled f v C = true)
    (he' : enabled f u C' = true) : enabled (closeAt f v D) u C' = true := by
  obtain ⟨D0, hr0, -, -, -⟩ := enabled_iff.1 he
  rw [hr] at hr0
  cases hr0
  obtain ⟨E, hu, hCE, ht, hb⟩ := enabled_iff.1 he'
  refine enabled_iff.2 ⟨E, (receipt_closeAt_iff h.one_receipt).2 ⟨hu, hvu⟩, hCE, fun c hc => ?_,
    fun b hbm => hb b (mem_closeAt_bonds.1 hbm).1⟩
  exact mem_closeAt_live.2 (Or.inr ⟨ht c hc, fun hcD =>
    hvu (h.one_parent _ (lookup_eq_some_mem hu) _ (lookup_eq_some_mem hr) c hc hcD)⟩)

/-- §10: two enabled returns reach the same state in either order. -/
theorem closeAt_comm {f : Forest} (h : OneReceipt f) {v u : Addr} {D E : List Addr}
    (hv : v ∉ E) (hu : u ∉ D) :
    SameState (closeAt (closeAt f v D) u E) (closeAt (closeAt f u E) v D) := by
  have h1 : OneReceipt (closeAt f v D) := h.sublist ((List.filter_sublist).map _)
  have h2 : OneReceipt (closeAt f u E) := h.sublist ((List.filter_sublist).map _)
  have hf : ∀ w X, receipt (closeAt (closeAt f v D) u E) w = some X ↔
      receipt (closeAt (closeAt f u E) v D) w = some X := by
    intro w X
    rw [receipt_closeAt_iff h1, receipt_closeAt_iff h2, receipt_closeAt_iff h,
      receipt_closeAt_iff h]
    tauto
  have hb : ∀ b, b ∈ (closeAt (closeAt f v D) u E).bonds ↔
      b ∈ (closeAt (closeAt f u E) v D).bonds := by
    intro b
    simp only [mem_closeAt_bonds]
    tauto
  refine ⟨fun c => ?_, fun w X hX => ⟨X, (hf w X).1 hX, fun _ => Iff.rfl⟩,
    fun w X hX => ⟨X, (hf w X).2 hX, fun _ => Iff.rfl⟩,
    fun b hbm => ⟨b, (hb b).1 hbm, rfl, fun _ => Iff.rfl⟩,
    fun b hbm => ⟨b, (hb b).2 hbm, rfl, fun _ => Iff.rfl⟩⟩
  simp only [mem_closeAt_live]
  constructor
  · rintro (rfl | ⟨rfl | ⟨hc, hcD⟩, hcE⟩)
    · exact Or.inr ⟨Or.inl rfl, hu⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨hc, hcE⟩, hcD⟩
  · rintro (rfl | ⟨rfl | ⟨hc, hcE⟩, hcD⟩)
    · exact Or.inr ⟨Or.inl rfl, hv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨hc, hcD⟩, hcE⟩

/-- The same, for any two distinct enabled returns of a reachable forest. -/
theorem returns_commute {f : Forest} (h : WF f) {v u : Addr} {C C' : List Addr}
    (hvu : u ≠ v) (he : enabled f v C = true) (he' : enabled f u C' = true) :
    legal f [.ret v C, .ret u C'] = true ∧ legal f [.ret u C', .ret v C] = true ∧
    SameState (exec f [.ret v C, .ret u C']) (exec f [.ret u C', .ret v C]) := by
  obtain ⟨D, hr, -, ht, -⟩ := enabled_iff.1 he
  obtain ⟨E, hu, -, ht', -⟩ := enabled_iff.1 he'
  have a := enabled_closeAt_other h hvu hr he he'
  have b := enabled_closeAt_other h (Ne.symm hvu) hu he' he
  have s1 : step f (.ret v C) = some (closeAt f v D) := by simp [step, he, hr]
  have s2 : step f (.ret u C') = some (closeAt f u E) := by simp [step, he', hu]
  have s3 : step (closeAt f v D) (.ret u C') = some (closeAt (closeAt f v D) u E) := by
    simp [step, a, (receipt_closeAt_iff h.one_receipt).2 ⟨hu, hvu⟩]
  have s4 : step (closeAt f u E) (.ret v C) = some (closeAt (closeAt f u E) v D) := by
    simp [step, b, (receipt_closeAt_iff h.one_receipt).2 ⟨hr, Ne.symm hvu⟩]
  refine ⟨by simp [legal, s1, s3], by simp [legal, s2, s4], ?_⟩
  simp only [exec, s1, s2, s3, s4, Option.getD_some]
  exact closeAt_comm h.one_receipt (fun hc => h.src_closed _ (lookup_eq_some_mem hr) (ht' v hc))
    (fun hc => h.src_closed _ (lookup_eq_some_mem hu) (ht u hc))


/-! ## 7. Signed lanes (§02, §05) -/

/-- Terminal leaves below the occurrence c, following receipts for at most n levels. -/
def below (f : Forest) : ℕ → Addr → List Addr
  | 0, _ => []
  | n + 1, c =>
    if mem c f.live then [c]
    else match receipt f c with
      | none => []
      | some D => D.flatMap (below f n)

/-- Number of leaves at the port rooted at r. -/
def portCount (f : Forest) (r : Addr) : ℕ := (below f (f.next + 1) r).length

/-- §02: the signed readout |P| − |N| at the ordered ports P, N. -/
def signed (f : Forest) (P N : Addr) : ℤ := (portCount f P : ℤ) - portCount f N

/-- Under WF, fuel exceeding the gap between c and the allocator is enough. -/
theorem below_fuel {f : Forest} (h : WF f) :
    ∀ n m c, f.next < c + n → f.next < c + m → below f n c = below f m c
  | 0, m, c, hn, _ => by
    have : c ∉ f.live := fun hc => by have := h.live_lt c hc; (dsimp only [Addr] at *; omega)
    have h0 : ∀ k, below f k c = [] := by
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        have hr : receipt f c = none := lookup_eq_none_iff.2 fun r hr e => by
          have := h.src_lt r hr; subst e; (dsimp only [Addr] at *; omega)
        simp [below, mem, this, hr]
    rw [h0, h0]
  | n + 1, 0, c, _, hm => by
    have : c ∉ f.live := fun hc => by have := h.live_lt c hc; (dsimp only [Addr] at *; omega)
    have hr : receipt f c = none := lookup_eq_none_iff.2 fun r hr e => by
      have := h.src_lt r hr; subst e; (dsimp only [Addr] at *; omega)
    simp [below, mem, this, hr]
  | n + 1, m + 1, c, hn, hm => by
    simp only [below]
    split_ifs
    · rfl
    · cases hr : receipt f c with
      | none => rfl
      | some D =>
        simp only
        apply List.flatMap_congr
        intro d hd
        have := (h.child_gt _ (lookup_eq_some_mem hr) d hd).1
        dsimp at this
        exact below_fuel h n m d (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)

/-- §05: −A = (N, P). Swapping the ports negates the readout. -/
theorem signed_swap (f : Forest) (P N : Addr) : signed f N P = -signed f P N := by
  simp [signed]

/-- §02: the worked example k = −6, and its return to both seeds. -/
def minus6 : Forest := exec (seeds 2) [T_ 1, T_ 4, T_ 7]

theorem fixture_signed :
    signed (seeds 2) 0 1 = 0 ∧ signed (exec (seeds 2) [T_ 1]) 0 1 = -2 ∧
    signed (exec (seeds 2) [T_ 1, T_ 4]) 0 1 = -4 ∧ signed minus6 0 1 = -6 ∧
    below minus6 12 1 = [2, 3, 5, 6, 8, 9, 10] ∧
    legal minus6 [R_ 7 [8, 9, 10], R_ 4 [5, 6, 7], R_ 1 [2, 3, 4]] = true ∧
    exec minus6 [R_ 7 [8, 9, 10], R_ 4 [5, 6, 7], R_ 1 [2, 3, 4]] = ⟨[1, 0], [], [], 11⟩ := by
  decide

/-- The unsigned leaf count does not know the signed readout. -/
theorem count_not_knows_signed :
    ¬ SeenBy (fun s => count (pick (exec (seeds 2) [D_ 0]) (exec (seeds 2) [D_ 1]) s))
      (fun s => signed (pick (exec (seeds 2) [D_ 0]) (exec (seeds 2) [D_ 1]) s) 0 1) :=
  not_seenBy true false rfl (by decide)

theorem below_congr {f g : Forest} {K : Addr → Prop}
    (hK : ∀ c, K c → mem c f.live = mem c g.live ∧ receipt f c = receipt g c ∧
      ∀ D, receipt f c = some D → ∀ d ∈ D, K d) :
    ∀ n c, K c → below f n c = below g n c
  | 0, _, _ => rfl
  | n + 1, c, hc => by
    obtain ⟨h1, h2, h3⟩ := hK c hc
    simp only [below, h1]
    rw [← h2]
    cases hr : receipt f c with
    | none => rfl
    | some D =>
      simp only
      rw [List.flatMap_congr fun d hd => below_congr hK n d (h3 D hr d hd)]

/-- For any family of reachable forests: if every address in a receipt-closed set K
containing both ports has its record at p, then p knows the signed readout. -/
theorem signed_known {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
    {F : S → Forest} {addr : V → Addr} {y : V → E2} {p : E2} {P N : Addr} {K : Addr → Prop}
    (hwf : ∀ s, WF (F s)) (hP : K P) (hN : K N)
    (hcl : ∀ s c, K c → ∀ D, receipt (F s) c = some D → ∀ d ∈ D, K d)
    (hat : ∀ c, K c → At addr y p c) :
    Seen (records F addr) y p (fun s => signed (F s) P N) := by
  refine seen_iff.2 fun s t he => ?_
  have key : ∀ c, K c → mem c (F s).live = mem c (F t).live ∧ receipt (F s) c = receipt (F t) c ∧
      ∀ D, receipt (F s) c = some D → ∀ d ∈ D, K d := by
    intro c hc
    obtain ⟨w, rfl, hw⟩ := hat c hc
    exact ⟨congrArg Rec.live (he w hw), congrArg Rec.fan (he w hw), hcl s _ hc⟩
  have hpc : ∀ r, K r → portCount (F s) r = portCount (F t) r := by
    intro r hr
    unfold portCount
    have e1 := below_fuel (hwf s) ((F s).next + 1) ((F s).next + (F t).next + 1) r
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    have e2 := below_fuel (hwf t) ((F t).next + 1) ((F s).next + (F t).next + 1) r
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    rw [e1, e2, below_congr key _ r hr]
  simp only [signed, hpc P hP, hpc N hN]

/-- One port's leaf count alone does not know the signed readout. -/
theorem one_port_not_knows_signed :
    ¬ SeenBy (fun s => portCount (pick (seeds 2) (exec (seeds 2) [D_ 1]) s) 0)
      (fun s => signed (pick (seeds 2) (exec (seeds 2) [D_ 1]) s) 0 1) :=
  not_seenBy true false rfl (by decide)

/-- The hypotheses of signed_known are satisfiable: legs for addresses 0-3 at one point. -/
theorem fixture_signed_known :
    Seen (records (pick (exec (seeds 2) [D_ 0]) (exec (seeds 2) [D_ 1])) (fun w : Fin 4 => w.val))
      (fun _ => 0) 0
      (fun s => signed (pick (exec (seeds 2) [D_ 0]) (exec (seeds 2) [D_ 1]) s) 0 1) := by
  refine signed_known (K := fun c => c < 4) (fun s => ?_) (by decide) (by decide) ?_
    fun c hc => ⟨⟨c, hc⟩, rfl, rfl⟩
  · cases s <;> exact wf_exec (wf_seeds 2) _
  · intro s c hc D hD d hd
    have key : ∀ s : Bool, ∀ c : Fin 4,
        ((receipt (pick (exec (seeds 2) [D_ 0]) (exec (seeds 2) [D_ 1]) s) c.val).getD []).all
          (fun d => decide (d < 4)) = true := by decide
    have := key s ⟨c, hc⟩
    simp only [hD, Option.getD_some, List.all_eq_true, decide_eq_true_eq] at this
    exact this d hd

end FanForestKnowsAt

#print axioms FanForestKnowsAt.knowsAt_iff_factorsThrough
#print axioms FanForestKnowsAt.knowsAt_iff_exists_decoder
#print axioms FanForestKnowsAt.knowsAt_empty_iff
#print axioms FanForestKnowsAt.entropy_le_of_knowsAt
#print axioms FanForestKnowsAt.isPatternTensor_obs
#print axioms FanForestKnowsAt.tot_obs
#print axioms FanForestKnowsAt.knowsAt_obs_iff
#print axioms FanForestKnowsAt.seen_iff
#print axioms FanForestKnowsAt.seenBy_iff
#print axioms FanForestKnowsAt.not_seenBy
#print axioms FanForestKnowsAt.knowsAt_ignores_mass
#print axioms FanForestKnowsAt.obs_img
#print axioms FanForestKnowsAt.sameSet_iff
#print axioms FanForestKnowsAt.enabled_iff_bonds
#print axioms FanForestKnowsAt.enabled_iff
#print axioms FanForestKnowsAt.refused_unchanged
#print axioms FanForestKnowsAt.count_splitAt
#print axioms FanForestKnowsAt.Splits.count_eq
#print axioms FanForestKnowsAt.free_iff
#print axioms FanForestKnowsAt.localGuard_eq
#print axioms FanForestKnowsAt.enabled_congr_receipt
#print axioms FanForestKnowsAt.enabled_congr
#print axioms FanForestKnowsAt.recAt_hold_ne
#print axioms FanForestKnowsAt.enabled_hold
#print axioms FanForestKnowsAt.guard_known
#print axioms FanForestKnowsAt.at_of_guard_known
#print axioms FanForestKnowsAt.guard_known_iff
#print axioms FanForestKnowsAt.no_point_knows_of_spread
#print axioms FanForestKnowsAt.guardTensor_img
#print axioms FanForestKnowsAt.guard_leg_free
#print axioms FanForestKnowsAt.fixture_bonds
#print axioms FanForestKnowsAt.fixture_products
#print axioms FanForestKnowsAt.fixture_guard_known_iff
#print axioms FanForestKnowsAt.count_not_knows_guard
#print axioms FanForestKnowsAt.count_not_knows_receipts
#print axioms FanForestKnowsAt.bare_word_not_knows_state
#print axioms FanForestKnowsAt.state_not_knows_history
#print axioms FanForestKnowsAt.history_knows_guard
#print axioms FanForestKnowsAt.trajectory_knows_readout
#print axioms FanForestKnowsAt.countVec_not_knows_history
#print axioms FanForestKnowsAt.pt_ne
#print axioms FanForestKnowsAt.guard_known_iff_hits
#print axioms FanForestKnowsAt.guard_known_of_determines
#print axioms FanForestKnowsAt.at_of_separates
#print axioms FanForestKnowsAt.determines_fan
#print axioms FanForestKnowsAt.guard_known_iff_of_separates
#print axioms FanForestKnowsAt.guard_known_iff_exits
#print axioms FanForestKnowsAt.determines_exits_of_receipt
#print axioms FanForestKnowsAt.no_point_knows_of_separates
#print axioms FanForestKnowsAt.recAt_holdAll_congr
#print axioms FanForestKnowsAt.enabled_holdAll_iff
#print axioms FanForestKnowsAt.cube_guard_known_iff
#print axioms FanForestKnowsAt.hold_guard_known_iff_general
#print axioms FanForestKnowsAt.exits_separated_not_sufficient
#print axioms FanForestKnowsAt.cross_guard_known_iff
#print axioms FanForestKnowsAt.shared_hold_one_suffices
#print axioms FanForestKnowsAt.lookup_eq_some_mem
#print axioms FanForestKnowsAt.lookup_eq_none_iff
#print axioms FanForestKnowsAt.lookup_of_mem
#print axioms FanForestKnowsAt.receipt_iff_mem
#print axioms FanForestKnowsAt.mem_fresh
#print axioms FanForestKnowsAt.wf_seeds
#print axioms FanForestKnowsAt.wf_splitAt
#print axioms FanForestKnowsAt.mem_closeAt_live
#print axioms FanForestKnowsAt.mem_closeAt_fans
#print axioms FanForestKnowsAt.mem_closeAt_bonds
#print axioms FanForestKnowsAt.wf_closeAt
#print axioms FanForestKnowsAt.step_cases
#print axioms FanForestKnowsAt.wf_step
#print axioms FanForestKnowsAt.wf_exec
#print axioms FanForestKnowsAt.oneReceipt_exec
#print axioms FanForestKnowsAt.wf_guard_hyps
#print axioms FanForestKnowsAt.closeAt_spec
#print axioms FanForestKnowsAt.next_le_step
#print axioms FanForestKnowsAt.sameBond_iff
#print axioms FanForestKnowsAt.step_bond_iff
#print axioms FanForestKnowsAt.bond_idempotent
#print axioms FanForestKnowsAt.split_ignores_bonds
#print axioms FanForestKnowsAt.returnRefusal_eq_none_iff
#print axioms FanForestKnowsAt.refusal_eq_none_iff
#print axioms FanForestKnowsAt.returnRefusal_held
#print axioms FanForestKnowsAt.trace_fst
#print axioms FanForestKnowsAt.trace_moves
#print axioms FanForestKnowsAt.fixture_refusals
#print axioms FanForestKnowsAt.guard_not_knows_reason
#print axioms FanForestKnowsAt.enabled_of_sameState
#print axioms FanForestKnowsAt.SameState.enabled_eq
#print axioms FanForestKnowsAt.receipt_closeAt_iff
#print axioms FanForestKnowsAt.enabled_closeAt_other
#print axioms FanForestKnowsAt.closeAt_comm
#print axioms FanForestKnowsAt.returns_commute
#print axioms FanForestKnowsAt.below_fuel
#print axioms FanForestKnowsAt.signed_swap
#print axioms FanForestKnowsAt.fixture_signed
#print axioms FanForestKnowsAt.count_not_knows_signed
#print axioms FanForestKnowsAt.below_congr
#print axioms FanForestKnowsAt.signed_known
#print axioms FanForestKnowsAt.one_port_not_knows_signed
#print axioms FanForestKnowsAt.fixture_signed_known
