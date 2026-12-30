import DeterminationMap

/-!
# General centroid and ternary owner for every wire word

gfy's dyadicCentroidOfWire and ternaryOwnerOfWire (ported in ReadoutHistory) are lookup
tables. This file replaces them by readouts computed from a construction.

## Sources
* The paper (rev. 04) defines D, T, B, R on a live graph. It has no centroid and no mass.
  It says D implies no default continuation and T no privileged child (§01), and that a bare
  word omits addresses (§A.5). Any centroid of a bare word therefore needs a declared recipe.
* gfy's ShadowsSpace001Thirds gives that recipe: x = B(a, B(x, b)), starting from all mass
  unfinished. ShadowsSpace001FreezeOrder reads T as the exact fixed point (2/3, 1/3, 0) and
  records ternary ownership only when a genuine T ran. gfy's WP 6.9 spells depth n as 2n D's.

## The recipe (choices marked * are Grok Bot's)
* *The word is read as live moves on one seed, forming a chain of nested fans with one
  prebound continuation (the shape of the paper's §10).
* D halves the open mass. One half is parked, the other continues. Parked halves go to a, b,
  a, b, ... by the number of live D fans above, which unrolls gfy's recurrence.
* T gives 2/3 of the open mass to a and 1/3 to b, closing it (gfy's cExactTernary).
  *Later splits continue inside T's first child and keep that child's owner.
* B moves no mass. *It puts a foreign hold on the innermost live fan. With no live fan it
  bonds the seed, which no return touches. *Holds are never released.
* R closes the innermost live fan unless it is held. A refused R changes nothing (§04).
* *centroidG is reduced to lowest terms, so equal rational weights are equal values.
* *ownerG records the mass assigned by live T fans, as reduced relative numerators.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace DetMapGeneral

open ReadoutHistoryBridge
open DeterminationMap (Det Same IsJoin both det_of_comp det_refl det_trans not_det_of_pair
  det_both_iff det_restrict Node node Sep cell check_sound)

/-! ## 1. Exact weights -/

/-- Reduce a weight vector to lowest terms. -/
def reduce (w : Weight3) : Weight3 :=
  let g := Nat.gcd (Nat.gcd w.wa w.wb) (Nat.gcd w.wc w.den)
  ⟨w.wa / g, w.wb / g, w.wc / g, w.den / g⟩

/-- gfy's sameWeights. -/
def sameWeights (p q : Weight3) : Prop :=
  p.wa * q.den = q.wa * p.den ∧ p.wb * q.den = q.wb * p.den ∧ p.wc * q.den = q.wc * p.den

theorem gcd4_dvd (w : Weight3) :
    let g := Nat.gcd (Nat.gcd w.wa w.wb) (Nat.gcd w.wc w.den)
    g ∣ w.wa ∧ g ∣ w.wb ∧ g ∣ w.wc ∧ g ∣ w.den :=
  ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
   (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
   (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _),
   (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)⟩

theorem reduce_same (w : Weight3) (h : 0 < w.den) : sameWeights (reduce w) w := by
  obtain ⟨ha, hb, hc, hd⟩ := gcd4_dvd w
  have key : ∀ x y g : ℕ, 0 < g → g ∣ x → g ∣ y → x / g * y = x * (y / g) := by
    intro x y g hg hx hy
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hx, Nat.mul_left_comm, Nat.mul_div_cancel' hy]
  have hg := Nat.pos_of_dvd_of_pos hd h
  exact ⟨key _ _ _ hg ha hd, key _ _ _ hg hb hd, key _ _ _ hg hc hd⟩

theorem reduce_conserved (w : Weight3) (h : w.wa + w.wb + w.wc = w.den) (hp : 0 < w.den) :
    (reduce w).wa + (reduce w).wb + (reduce w).wc = (reduce w).den ∧ 0 < (reduce w).den := by
  obtain ⟨ha, hb, hc, hd⟩ := gcd4_dvd w
  have hg := Nat.pos_of_dvd_of_pos hd hp
  refine ⟨?_, Nat.div_pos (Nat.le_of_dvd hp hd) hg⟩
  simp only [reduce]
  rw [← Nat.add_div_of_dvd_right ha, ← Nat.add_div_of_dvd_right (Nat.dvd_add ha hb), h]

theorem reduce_wc_zero (w : Weight3) (hp : 0 < w.den) : (reduce w).wc = 0 ↔ w.wc = 0 := by
  obtain ⟨-, -, hc, hd⟩ := gcd4_dvd w
  have hg := Nat.pos_of_dvd_of_pos hd hp
  simp only [reduce]
  constructor
  · intro e
    have := Nat.mul_div_cancel' hc
    rw [e] at this; simpa using this.symm
  · intro e; rw [e]; simp

theorem reduce_of_one (a b d : ℕ) : reduce ⟨a, b, 1, d⟩ = ⟨a, b, 1, d⟩ := by
  simp [reduce]

/-! ## 2. Explicit constructions (gfy's midpoint trees) -/

inductive Addr where
  | a | b | c
  deriving DecidableEq, Repr

/-- gfy's B(x, y) is mid x y, counted by gfy as one D. tri x y z is one T. -/
inductive MTree where
  | leaf : Addr → MTree
  | mid : MTree → MTree → MTree
  | tri : MTree → MTree → MTree → MTree
  deriving DecidableEq, Repr

namespace MTree

/-- Largest number of binary splits on a root-to-leaf path. -/
def e2 : MTree → ℕ
  | leaf _ => 0
  | mid l r => max l.e2 r.e2 + 1
  | tri x y z => max x.e2 (max y.e2 z.e2)

def e3 : MTree → ℕ
  | leaf _ => 0
  | mid l r => max l.e3 r.e3
  | tri x y z => max x.e3 (max y.e3 z.e3) + 1

def nD : MTree → ℕ
  | leaf _ => 0
  | mid l r => l.nD + r.nD + 1
  | tri x y z => x.nD + y.nD + z.nD

def nT : MTree → ℕ
  | leaf _ => 0
  | mid l r => l.nT + r.nT
  | tri x y z => x.nT + y.nT + z.nT + 1

def leaves : MTree → ℕ
  | leaf _ => 1
  | mid l r => l.leaves + r.leaves
  | tri x y z => x.leaves + y.leaves + z.leaves

/-- The paper's count: 1 + d + 2t leaves. -/
theorem leaves_eq (t : MTree) : t.leaves = 1 + t.nD + 2 * t.nT := by
  induction t <;> simp only [leaves, nD, nT] <;> omega

/-- Combine two halves over the common denominator 2 * lcm. -/
def half (p q : Weight3) : Weight3 :=
  let L := Nat.lcm p.den q.den
  ⟨p.wa * (L / p.den) + q.wa * (L / q.den), p.wb * (L / p.den) + q.wb * (L / q.den),
   p.wc * (L / p.den) + q.wc * (L / q.den), 2 * L⟩

def third (p q r : Weight3) : Weight3 :=
  let L := Nat.lcm p.den (Nat.lcm q.den r.den)
  ⟨p.wa * (L / p.den) + q.wa * (L / q.den) + r.wa * (L / r.den),
   p.wb * (L / p.den) + q.wb * (L / q.den) + r.wb * (L / r.den),
   p.wc * (L / p.den) + q.wc * (L / q.den) + r.wc * (L / r.den), 3 * L⟩

/-- Exact weights of a tree: every split shares its mass equally. -/
def weights : MTree → Weight3
  | leaf .a => ⟨1, 0, 0, 1⟩
  | leaf .b => ⟨0, 1, 0, 1⟩
  | leaf .c => ⟨0, 0, 1, 1⟩
  | mid l r => half l.weights r.weights
  | tri x y z => third x.weights y.weights z.weights

/-- The mass lying below ternary splits, over the same kind of denominator. -/
def owned : MTree → Weight3
  | leaf _ => ⟨0, 0, 0, 1⟩
  | mid l r => half l.owned r.owned
  | tri x y z => (tri x y z).weights

def Cons (w : Weight3) : Prop := w.wa + w.wb + w.wc = w.den ∧ 0 < w.den

theorem scale_sum (w : Weight3) (k : ℕ) (h : Cons w) :
    w.wa * k + w.wb * k + w.wc * k = w.den * k := by rw [← Nat.add_mul, ← Nat.add_mul, h.1]

theorem half_cons {p q : Weight3} (hp : Cons p) (hq : Cons q) : Cons (half p q) := by
  have h1 := scale_sum p (Nat.lcm p.den q.den / p.den) hp
  have h2 := scale_sum q (Nat.lcm p.den q.den / q.den) hq
  rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)] at h1
  rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)] at h2
  have := Nat.lcm_pos hp.2 hq.2
  simp only [Cons, half]; omega

theorem third_cons {p q r : Weight3} (hp : Cons p) (hq : Cons q) (hr : Cons r) :
    Cons (third p q r) := by
  have d1 : p.den ∣ Nat.lcm p.den (Nat.lcm q.den r.den) := Nat.dvd_lcm_left _ _
  have d2 : q.den ∣ Nat.lcm p.den (Nat.lcm q.den r.den) := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  have d3 : r.den ∣ Nat.lcm p.den (Nat.lcm q.den r.den) := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
  have h1 := scale_sum p (Nat.lcm p.den (Nat.lcm q.den r.den) / p.den) hp
  have h2 := scale_sum q (Nat.lcm p.den (Nat.lcm q.den r.den) / q.den) hq
  have h3 := scale_sum r (Nat.lcm p.den (Nat.lcm q.den r.den) / r.den) hr
  rw [Nat.mul_div_cancel' d1] at h1
  rw [Nat.mul_div_cancel' d2] at h2
  rw [Nat.mul_div_cancel' d3] at h3
  have := Nat.lcm_pos hp.2 (Nat.lcm_pos hq.2 hr.2)
  simp only [Cons, third]; omega

theorem weights_cons (t : MTree) : Cons t.weights := by
  induction t with
  | leaf x => cases x <;> simp [Cons, weights]
  | mid l r ihl ihr => exact half_cons ihl ihr
  | tri x y z ihx ihy ihz => exact third_cons ihx ihy ihz

/-- Ownership record: the owned mass as reduced relative numerators. -/
def ownerRec (a b c : ℕ) : TernaryOwner :=
  let g := Nat.gcd a (Nat.gcd b c)
  .exactThirds (a / g) (b / g) (c / g)

def owner (t : MTree) : TernaryOwner :=
  if t.nT = 0 then .none else ownerRec t.owned.wa t.owned.wb t.owned.wc

/-- The gfy Construction record computed from a tree. -/
def con (t : MTree) : DeterminationMap.Freeze.Con := ⟨t.weights, t.e2, t.owner, t.nD, t.nT, 0, 0⟩

end MTree

open MTree in
/-- The trees named in gfy's comments: B(B(a,b),c), B(a,B(b,c)), B(a,B(x,b)) and the exact
ternary split. The order of the three children of the ternary split is ours. -/
def namedTree : Fin 4 → MTree
  | 0 => mid (mid (leaf .a) (leaf .b)) (leaf .c)
  | 1 => mid (leaf .a) (mid (leaf .b) (leaf .c))
  | 2 => mid (leaf .a) (mid (leaf .c) (leaf .b))
  | 3 => tri (leaf .a) (leaf .a) (leaf .b)

/-- All four fields of each of gfy's named constructions are computed from its tree. -/
theorem named_trees_agree (i : Fin 4) : (namedTree i).con = DeterminationMap.Freeze.con i := by
  revert i; decide +kernel

/-- The named construction each Coupling witness stands for, per gfy's comments. -/
def witnessTree : Fin 3 → MTree
  | 0 => namedTree 0
  | 1 => namedTree 2
  | 2 => namedTree 3

/-- The Coupling table agrees with the trees its comments name. -/
theorem table_agrees_with_named_trees (i : Fin 3) :
    (witnessTree i).weights = dyadicCentroidOfWire (ClassicalShadowsBridge.gfyHist i) ∧
    (witnessTree i).owner = ternaryOwnerOfWire (ClassicalShadowsBridge.gfyHist i) := by
  revert i; decide +kernel

/-! ## 3. The live chain -/

/-- A live fan on the chain. -/
structure Fan where
  tern : Bool
  held : Bool
  deriving DecidableEq, Repr

/-- One move on the stack of live fans (innermost first). none means refused. -/
def step? (st : List Fan) : Op → Option (List Fan)
  | .D => some (⟨false, false⟩ :: st)
  | .T => some (⟨true, false⟩ :: st)
  | .B => match st with
    | [] => some []
    | f :: r => some (⟨f.tern, true⟩ :: r)
  | .R => match st with
    | ⟨_, false⟩ :: r => some r
    | _ => none

/-- A refused move changes nothing. -/
def step (st : List Fan) (o : Op) : List Fan := (step? st o).getD st

def run (w : List Op) : List Fan := w.foldl step []

/-- Whether no move of the word is refused. -/
def legalFrom : List Fan → List Op → Bool
  | _, [] => true
  | st, o :: w => match step? st o with
    | some st' => legalFrom st' w
    | none => false

def legal (w : List Op) : Bool := legalFrom [] w

/-- The live chain from the root down; true is a ternary fan. -/
def chainOf (w : List Op) : List Bool := (run w).reverse.map Fan.tern

/-- Splits below a closing T stay inside one owner. -/
def inside (x : Addr) : List Bool → MTree
  | [] => .leaf x
  | false :: r => .mid (inside x r) (.leaf x)
  | true :: r => .tri (inside x r) (.leaf x) (.leaf x)

/-- The tree the chain builds. phase = false parks the next half on a. -/
def chainTree : Bool → List Bool → MTree
  | _, [] => .leaf .c
  | _, true :: r => .tri (inside .a r) (.leaf .a) (.leaf .b)
  | false, false :: r => .mid (.leaf .a) (chainTree true r)
  | true, false :: r => .mid (chainTree false r) (.leaf .b)

/-- Weights of the chain, computed directly. -/
def rawOf : Bool → List Bool → Weight3
  | _, [] => ⟨0, 0, 1, 1⟩
  | _, true :: _ => ⟨2, 1, 0, 3⟩
  | false, false :: r => let v := rawOf true r; ⟨v.den + v.wa, v.wb, v.wc, 2 * v.den⟩
  | true, false :: r => let v := rawOf false r; ⟨v.wa, v.wb + v.den, v.wc, 2 * v.den⟩

def centroidOfChain (ch : List Bool) : Weight3 := reduce (rawOf false ch)

/-- Mass assigned by the closing ternary fan. -/
def ownedOf : List Bool → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | true :: _ => (2, 1, 0)
  | false :: r => ownedOf r

def ownerOfChain (ch : List Bool) : TernaryOwner :=
  if ch.contains true then MTree.ownerRec (ownedOf ch).1 (ownedOf ch).2.1 (ownedOf ch).2.2 else .none

/-- General centroid of a wire word. -/
def centroidG (w : List Op) : Weight3 := centroidOfChain (chainOf w)

/-- General ternary ownership record of a wire word. -/
def ownerG (w : List Op) : TernaryOwner := ownerOfChain (chainOf w)

/-! ### Invariants -/

theorem rawOf_inv (ch : List Bool) (p : Bool) :
    MTree.Cons (rawOf p ch) ∧ (rawOf p ch).wc = if ch.contains true then 0 else 1 := by
  induction ch generalizing p with
  | nil => simp [rawOf, MTree.Cons]
  | cons t r ih =>
    cases t
    · cases p
      · have := ih true; simp only [rawOf, MTree.Cons] at *; simp at *; omega
      · have := ih false; simp only [rawOf, MTree.Cons] at *; simp at *; omega
    · simp [rawOf, MTree.Cons]

theorem ownerOfChain_eq (ch : List Bool) :
    ownerOfChain ch = if ch.contains true then .exactThirds 2 1 0 else .none := by
  have : true ∈ ch → ownedOf ch = (2, 1, 0) := by
    induction ch with
    | nil => simp
    | cons t r ih => cases t <;> simp_all [ownedOf]
  unfold ownerOfChain
  by_cases h : true ∈ ch
  · simp [h, this h]; decide +kernel
  · simp [h]

/-- The owner read off the general centroid: a closed chain has no unfinished mass. -/
def ownerFromCentroid (c : Weight3) : TernaryOwner := if c.wc = 0 then .exactThirds 2 1 0 else .none

theorem ownerFromCentroid_eq (ch : List Bool) :
    ownerFromCentroid (centroidOfChain ch) = ownerOfChain ch := by
  obtain ⟨hc, hw⟩ := rawOf_inv ch false
  have hz := reduce_wc_zero _ hc.2
  rw [ownerOfChain_eq]
  simp only [ownerFromCentroid, centroidOfChain, hz, hw]
  split_ifs <;> simp_all

theorem centroidG_conserved (w : List Op) : MTree.Cons (centroidG w) :=
  reduce_conserved _ (rawOf_inv _ false).1.1 (rawOf_inv _ false).1.2

theorem ownerG_eq_none_iff (w : List Op) : ownerG w = .none ↔ true ∉ chainOf w := by
  simp only [ownerG, ownerOfChain_eq]; split_ifs <;> simp_all

/-! ### Correspondence with the explicit tree -/

theorem inside_counts (x : Addr) (r : List Bool) :
    (inside x r).nT = r.count true ∧ (inside x r).nD = r.count false := by
  induction r with
  | nil => simp [inside, MTree.nT, MTree.nD]
  | cons t r ih => cases t <;> simp [inside, MTree.nT, MTree.nD, ih.1, ih.2]

theorem chainTree_counts (ch : List Bool) (p : Bool) :
    (chainTree p ch).nT = ch.count true ∧ (chainTree p ch).nD = ch.count false := by
  induction ch generalizing p with
  | nil => simp [chainTree, MTree.nT, MTree.nD]
  | cons t r ih =>
    cases t
    · cases p <;> simp [chainTree, MTree.nT, MTree.nD, (ih _).1, (ih _).2]
    · simp [chainTree, MTree.nT, MTree.nD, (inside_counts .a r).1, (inside_counts .a r).2]

/-- The tree built by a word has 1 + d + 2t leaves over its live fans. -/
theorem chain_leaves (w : List Op) :
    (chainTree false (chainOf w)).leaves =
      1 + (chainOf w).count false + 2 * (chainOf w).count true := by
  rw [MTree.leaves_eq, (chainTree_counts _ _).1, (chainTree_counts _ _).2]

/-- v is u scaled by k. -/
def scaled (k : ℕ) (u v : Weight3) : Prop :=
  0 < k ∧ v = ⟨k * u.wa, k * u.wb, k * u.wc, k * u.den⟩

theorem inside_weights (r : List Bool) : ∃ k, scaled k ⟨1, 0, 0, 1⟩ (inside .a r).weights := by
  induction r with
  | nil => exact ⟨1, by decide, rfl⟩
  | cons t r ih =>
    obtain ⟨k, hk, e⟩ := ih
    cases t
    · refine ⟨2 * k, by omega, ?_⟩
      simp [inside, MTree.weights, e, MTree.half, Nat.div_self hk]; ring
    · refine ⟨3 * k, by omega, ?_⟩
      simp [inside, MTree.weights, e, MTree.third, Nat.div_self hk]; ring

theorem rawOf_tree (ch : List Bool) (p : Bool) :
    ∃ k, scaled k (rawOf p ch) (chainTree p ch).weights := by
  induction ch generalizing p with
  | nil => exact ⟨1, by decide, rfl⟩
  | cons t r ih =>
    cases t
    · cases p
      · obtain ⟨k, hk, e⟩ := ih true
        have hd : 0 < k * (rawOf true r).den := Nat.mul_pos hk (rawOf_inv r true).1.2
        refine ⟨k, hk, ?_⟩
        simp only [chainTree, MTree.weights, e, MTree.half, rawOf, Nat.lcm_one_left,
          Nat.div_self hd, Nat.div_one]
        congr 1 <;> ring
      · obtain ⟨k, hk, e⟩ := ih false
        have hd : 0 < k * (rawOf false r).den := Nat.mul_pos hk (rawOf_inv r false).1.2
        refine ⟨k, hk, ?_⟩
        simp only [chainTree, MTree.weights, e, MTree.half, rawOf, Nat.lcm_one_right,
          Nat.div_self hd, Nat.div_one]
        congr 1 <;> ring
    · obtain ⟨k, hk, e⟩ := inside_weights r
      refine ⟨k, hk, ?_⟩
      simp [chainTree, MTree.weights, e, MTree.third, rawOf, Nat.div_self hk]; omega

theorem reduce_scaled (k a b c d : ℕ) (hk : 0 < k) :
    reduce ⟨k * a, k * b, k * c, k * d⟩ = reduce ⟨a, b, c, d⟩ := by
  simp only [reduce, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk]

/-- centroidG is the reduced weight vector of the tree the word builds. -/
theorem centroidG_eq_tree (w : List Op) :
    centroidG w = reduce (chainTree false (chainOf w)).weights := by
  obtain ⟨k, hk, e⟩ := rawOf_tree (chainOf w) false
  rw [e, reduce_scaled _ _ _ _ _ hk]; rfl

theorem owned_tree (ch : List Bool) (p : Bool) (h : true ∈ ch) :
    ∃ k, 0 < k ∧ (chainTree p ch).owned.wa = 2 * k ∧ (chainTree p ch).owned.wb = k ∧
      (chainTree p ch).owned.wc = 0 ∧ 0 < (chainTree p ch).owned.den := by
  induction ch generalizing p with
  | nil => simp at h
  | cons t r ih =>
    cases t
    · have h' : true ∈ r := by simpa using h
      cases p
      · obtain ⟨k, hk, a, b, c, d⟩ := ih true h'
        refine ⟨k, hk, ?_⟩
        simp [chainTree, MTree.owned, MTree.half, a, b, c, Nat.div_self d, d]
      · obtain ⟨k, hk, a, b, c, d⟩ := ih false h'
        refine ⟨k, hk, ?_⟩
        simp [chainTree, MTree.owned, MTree.half, a, b, c, Nat.div_self d, d]
    · obtain ⟨k, hk, e⟩ := inside_weights r
      exact ⟨k, hk, by simp [chainTree, MTree.owned, MTree.weights, e, MTree.third, Nat.div_self hk]; omega⟩

/-- ownerG is the ownership record of the tree the word builds. -/
theorem ownerG_eq_tree (w : List Op) : ownerG w = (chainTree false (chainOf w)).owner := by
  simp only [ownerG, ownerOfChain_eq, MTree.owner, (chainTree_counts _ _).1]
  by_cases h : true ∈ chainOf w
  · obtain ⟨k, hk, a, b, c, -⟩ := owned_tree _ false h
    have : (chainOf w).count true ≠ 0 := (List.count_pos_iff.2 h).ne'
    simp [h, this, a, b, c, MTree.ownerRec, Nat.gcd_mul_right_right, Nat.mul_div_cancel _ hk,
      Nat.div_self hk]
  · simp [h, List.count_eq_zero_of_not_mem h]

/-! ### Facts about running words -/

/-- Words over D and T only. -/
def onlySplits (w : List Op) : Bool := w.all fun o => decide (o = .D ∨ o = .T)

theorem foldl_splits (w : List Op) (st : List Fan) (h : onlySplits w = true) :
    (w.foldl step st).reverse.map Fan.tern = st.reverse.map Fan.tern ++ w.map (fun o => decide (o = .T)) := by
  induction w generalizing st with
  | nil => simp
  | cons o w ih =>
    simp only [onlySplits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h.1 with rfl | rfl <;> simp [List.foldl, step, step?, ih _ h.2]

theorem chainOf_splits (w : List Op) (h : onlySplits w = true) :
    chainOf w = w.map (fun o => decide (o = .T)) := by
  simpa [chainOf, run] using foldl_splits w [] h

theorem legalFrom_splits (w : List Op) (st : List Fan) (h : onlySplits w = true) :
    legalFrom st w = true := by
  induction w generalizing st with
  | nil => rfl
  | cons o w ih =>
    simp only [onlySplits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h.1 with rfl | rfl <;> exact ih _ h.2

/-- R immediately after an unheld split restores both readouts. -/
theorem return_restores (w : List Op) (o : Op) (h : o = .D ∨ o = .T) :
    chainOf (w ++ [o, .R]) = chainOf w := by
  rcases h with rfl | rfl <;> simp [chainOf, run, List.foldl_append, step, step?]

/-- A hold keeps the fan alive against R. -/
theorem hold_blocks (w : List Op) (o : Op) (h : o = .D ∨ o = .T) :
    chainOf (w ++ [o, .B, .R]) = chainOf (w ++ [o]) ∧ legal (w ++ [o, .B, .R]) = false := by
  have gen : ∀ (st : List Fan) (w : List Op), legalFrom st (w ++ [o, .B, .R]) = false := by
    intro st w
    induction w generalizing st with
    | nil => rcases h with rfl | rfl <;> rfl
    | cons x w ih =>
      simp only [List.cons_append, legalFrom]
      split <;> simp [ih]
  refine ⟨?_, gen [] w⟩
  rcases h with rfl | rfl <;> simp [chainOf, run, List.foldl_append, step, step?]

/-! ## 4. Agreement with gfy -/

/-- gfy's WP 6.9 spelling of depth n. -/
def wireOfDepth (n : ℕ) : List Op := List.replicate (2 * n) .D

theorem chainOf_depth (n : ℕ) : chainOf (wireOfDepth n) = List.replicate (2 * n) false := by
  rw [chainOf_splits _ (by simp [onlySplits, wireOfDepth])]; simp [wireOfDepth]

theorem rawOf_depth (n : ℕ) :
    rawOf false (List.replicate (2 * n) false) =
      ⟨(Prereg001Other.Thirds.state n).a, (Prereg001Other.Thirds.state n).b, 1, 4 ^ n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a1, -, b1⟩ := DeterminationMap.Thirds.inv n
    obtain ⟨a2, -, b2⟩ := DeterminationMap.Thirds.inv (n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.replicate_succ, List.replicate_succ]
    simp only [rawOf, ih, Weight3.mk.injEq, true_and]
    rw [pow_succ] at b2 ⊢
    omega

/-- At every depth, gfy's D^(2n) wire gives gfy's unfinished-thirds state and no owner. -/
theorem thirds_agree (n : ℕ) :
    centroidG (wireOfDepth n) =
      ⟨(Prereg001Other.Thirds.state n).a, (Prereg001Other.Thirds.state n).b,
        (Prereg001Other.Thirds.state n).u, Prereg001Other.Thirds.denom n⟩ ∧
    ownerG (wireOfDepth n) = .none := by
  rw [(DeterminationMap.Thirds.inv n).2.1]
  simp only [centroidG, ownerG, chainOf_depth, centroidOfChain, rawOf_depth, reduce_of_one,
    ownerOfChain_eq]
  simp [Prereg001Other.Thirds.denom]

/-- [T]: both readouts agree with the table. -/
theorem agree_T : centroidG [.T] = dyadicCentroidOfWire [.T] ∧ ownerG [.T] = ternaryOwnerOfWire [.T] := by
  decide +kernel

/-- The owner agrees with the table on all three witness words. -/
theorem agree_owner (i : Fin 3) :
    ownerG (ClassicalShadowsBridge.gfyHist i) = ternaryOwnerOfWire (ClassicalShadowsBridge.gfyHist i) := by
  revert i; decide +kernel

/-- The empty word agrees with the table's default, which is gfy's depth-0 state. -/
theorem agree_nil : centroidG [] = dyadicCentroidOfWire [] ∧ ownerG [] = ternaryOwnerOfWire [] := by
  decide +kernel

/-- The gfy Construction record computed from a word. -/
def conOf (w : List Op) : DeterminationMap.Freeze.Con :=
  ⟨centroidG w, (chainTree false (chainOf w)).e2, ownerG w,
    (countVec w).d.toNat, (countVec w).t.toNat, (countVec w).b.toNat, (countVec w).r.toNat⟩

/-- FreezeOrder's cUnfinishedD1 and cExactTernary, all four fields, from the words their
own counts prescribe. -/
theorem freeze_agree :
    conOf [.D, .D] = DeterminationMap.Freeze.con 2 ∧ conOf [.T] = DeterminationMap.Freeze.con 3 := by
  decide +kernel

/-- cRightNest has the same centroid, exponent, owner and counts as [D, D]. -/
theorem freeze_right_agree : conOf [.D, .D] = DeterminationMap.Freeze.con 1 := by decide +kernel

/-- The value the table gives [B, D] is the value of FreezeOrder's spelling [D, D]. -/
theorem agree_BD_via_freeze : centroidG [.D, .D] = dyadicCentroidOfWire [.B, .D] := by decide +kernel

/-- gfy's two files spell the same construction differently. -/
theorem gfy_counts_differ :
    countVec [.D, .B] = ⟨1, 0, 1, 0⟩ ∧ (DeterminationMap.Freeze.con 0).counts = (2, 0, 0, 0) := by
  decide

/-- Number of T letters (b = true) or D letters (b = false). -/
def cnt (b : Bool) (w : List Op) : ℕ := (w.filter fun o => decide (o = if b then .T else .D)).length

/-- Obstruction. If a readout's denominator can only come from D and T splits (each D one
factor 2, each T one factor 3), it cannot match the table on [D, B] or on [B, D]. -/

theorem obstruction (f : List Op → Weight3)
    (hf : ∀ w, (f w).den ∣ 2 ^ cnt false w * 3 ^ cnt true w) :
    f [.D, .B] ≠ dyadicCentroidOfWire [.D, .B] ∧ f [.B, .D] ≠ dyadicCentroidOfWire [.B, .D] := by
  constructor <;> intro e
  · have := hf [.D, .B]; rw [e] at this; exact absurd this (by decide)
  · have := hf [.B, .D]; rw [e] at this; exact absurd this (by decide)

theorem rawOf_den_dvd (ch : List Bool) (p : Bool) :
    (rawOf p ch).den ∣ 2 ^ ch.count false * 3 ^ ch.count true := by
  induction ch generalizing p with
  | nil => simp [rawOf]
  | cons t r ih =>
    cases t
    · have : (rawOf p (false :: r)).den = 2 * (rawOf (!p) r).den := by cases p <;> rfl
      rw [this, List.count_cons_self, pow_succ, mul_comm (2 ^ _) 2, mul_assoc]
      simpa using Nat.mul_dvd_mul_left 2 (ih (!p))
    · simp only [rawOf, List.count_cons_self, pow_succ]
      exact Dvd.dvd.mul_left (Dvd.intro_left _ rfl) _

theorem step_le (st : List Fan) (o : Op) (b : Bool) :
    ((step st o).map Fan.tern).count b ≤ (st.map Fan.tern).count b + cnt b [o] := by
  rcases st with _ | ⟨⟨t, hd⟩, r⟩
  · cases o <;> cases b <;> simp [step, step?, cnt]
  · cases o <;> cases hd <;> cases t <;> cases b <;> simp [step, step?, cnt]

theorem stack_le (w : List Op) (st : List Fan) (b : Bool) :
    ((w.foldl step st).map Fan.tern).count b ≤ (st.map Fan.tern).count b + cnt b w := by
  induction w generalizing st with
  | nil => simp [cnt]
  | cons o w ih =>
    have h1 := ih (step st o)
    have h2 := step_le st o b
    have h3 : cnt b (o :: w) = cnt b [o] + cnt b w := by
      unfold cnt; rw [show o :: w = [o] ++ w from rfl, List.filter_append, List.length_append]
    rw [List.foldl_cons]; omega

theorem centroidG_den_dvd (w : List Op) :
    (centroidG w).den ∣ 2 ^ cnt false w * 3 ^ cnt true w := by
  have h1 : (centroidG w).den ∣ (rawOf false (chainOf w)).den :=
    Nat.div_dvd_of_dvd (gcd4_dvd _).2.2.2
  have hD := stack_le w [] false
  have hT := stack_le w [] true
  simp at hD hT
  refine h1.trans ((rawOf_den_dvd _ _).trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ?_) (Nat.pow_dvd_pow 3 ?_)))
  · simpa [chainOf, run, List.map_reverse] using hD
  · simpa [chainOf, run, List.map_reverse] using hT

/-- Consequently centroidG differs from the table on the two spellings that use B. -/
theorem disagree_B :
    centroidG [.D, .B] = ⟨1, 0, 1, 2⟩ ∧ centroidG [.B, .D] = ⟨1, 0, 1, 2⟩ ∧
    centroidG [.D, .B] ≠ dyadicCentroidOfWire [.D, .B] ∧
    centroidG [.B, .D] ≠ dyadicCentroidOfWire [.B, .D] :=
  ⟨by decide +kernel, by decide +kernel, obstruction centroidG centroidG_den_dvd⟩

/-- cLeftNest's weights are outside the unfinished-thirds recipe: with unfinished mass left,
that mass is one unit of the denominator. -/
theorem left_nest_unreachable (w : List Op) : centroidG w ≠ ⟨1, 1, 2, 4⟩ := by
  intro e
  obtain ⟨hc, hw⟩ := rawOf_inv (chainOf w) false
  have h2 : (reduce (rawOf false (chainOf w))).wc = 2 := congrArg Weight3.wc e
  generalize rawOf false (chainOf w) = v at hc hw h2
  obtain ⟨a, b, c, d⟩ := v
  split_ifs at hw <;> simp only at hw <;> subst hw
  · rw [(reduce_wc_zero _ hc.2).2 rfl] at h2; omega
  · rw [reduce_of_one] at h2; simp at h2

/-! ### Robustness to two of our choices -/

/-- Alternative owner: the whole centroid of a construction containing a live T. -/
def ownerAlt (w : List Op) : TernaryOwner :=
  if (chainOf w).contains true then
    .exactThirds (centroidG w).wa (centroidG w).wb (centroidG w).wc else .none

theorem ownerAlt_agree : ownerAlt [.T] = ternaryOwnerOfWire [.T] := by decide +kernel

theorem centroid_det_ownerAlt : Det centroidG ownerAlt := by
  refine det_of_comp (fun c => if c.wc = 0 then .exactThirds c.wa c.wb c.wc else .none) fun w => ?_
  have h := ownerFromCentroid_eq (chainOf w)
  rw [ownerOfChain_eq] at h
  simp only [ownerAlt, ownerFromCentroid, centroidG] at *
  by_cases a : (centroidOfChain (chainOf w)).wc = 0 <;> by_cases b : true ∈ chainOf w <;> simp_all

theorem counts_not_det_ownerAlt : ¬ Det countVec ownerAlt :=
  not_det_of_pair [.T, .R] [.R, .T] (by decide) (by decide +kernel)

/-- Alternative centroid: keep the unreduced denominator. -/
def centroidRaw (w : List Op) : Weight3 := rawOf false (chainOf w)

theorem centroidRaw_det_owner : Det centroidRaw ownerG :=
  det_of_comp ownerFromCentroid fun w => by
    have hw := (rawOf_inv (chainOf w) false).2
    simp only [centroidRaw, ownerG, ownerFromCentroid, ownerOfChain_eq, hw]
    split_ifs <;> simp_all

/-! ## 5. What the centroid keeps -/

/-- The part of the chain that carries mass: the D fans above the first T, and that T. -/
def front : List Bool → List Bool
  | [] => []
  | true :: _ => [true]
  | false :: r => false :: front r

theorem rawOf_front (ch : List Bool) (p : Bool) : rawOf p (front ch) = rawOf p ch := by
  induction ch generalizing p with
  | nil => rfl
  | cons t r ih => cases t <;> cases p <;> simp [front, rawOf, ih]

theorem front_det_centroid : Det (fun w => front (chainOf w)) centroidG :=
  det_of_comp centroidOfChain fun w => by simp only [centroidOfChain, centroidG, rawOf_front]

/-- With an even number of D fans above it, a closing T lands exactly on (2/3, 1/3, 0). -/
theorem even_prefix_T (n : ℕ) :
    centroidOfChain (List.replicate (2 * n) false ++ [true]) = ⟨2, 1, 0, 3⟩ := by
  have : rawOf false (List.replicate (2 * n) false ++ [true]) =
      ⟨4 ^ n * 2, 4 ^ n * 1, 4 ^ n * 0, 4 ^ n * 3⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.replicate_succ, List.replicate_succ]
      simp only [List.cons_append, rawOf, ih, Weight3.mk.injEq, pow_succ]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [centroidOfChain, this, reduce_scaled _ _ _ _ _ (Nat.pow_pos (by decide))]
  decide +kernel

/-- gfy's no-go, for every word: without a live T the unfinished mass stays positive. -/
theorem no_T_unfinished (w : List Op) (h : true ∉ chainOf w) : (centroidG w).wc = 1 := by
  have hw := (rawOf_inv (chainOf w) false).2
  simp [h] at hw
  simp only [centroidG, centroidOfChain]
  generalize rawOf false (chainOf w) = v at hw
  obtain ⟨a, b, c, d⟩ := v
  simp only at hw; subst hw; rw [reduce_of_one]

/-- Both general readouts factor through gfy's trajectory decoder. -/
theorem factors_through_trajectory (w : List Op) :
    (invertTrajectory (forwardTrajectory w)).map centroidG = some (centroidG w) ∧
    (invertTrajectory (forwardTrajectory w)).map ownerG = some (ownerG w) := by
  rw [invert_trajectory_exact]; exact ⟨rfl, rfl⟩

/-! ### Counting T letters -/

theorem counts_t_pos (w : List Op) : 0 < (countVec w).t ↔ Op.T ∈ w := by
  induction w with
  | nil => simp [countVec, Vec4.zero]
  | cons o w ih =>
    have := (DeterminationMap.Wire.counts_nonneg w).2.1
    cases o <;> simp [countVec, Vec4.add, Vec4.basis, ih]; omega

theorem owner_of_splits (w : List Op) (h : onlySplits w = true) :
    (if 0 < (countVec w).t then TernaryOwner.exactThirds 2 1 0 else .none) = ownerG w := by
  simp only [ownerG, ownerOfChain_eq, chainOf_splits w h]
  by_cases m : Op.T ∈ w
  · rw [ite_eq_left ((counts_t_pos w).2 m)]; simp [m]
  · rw [ite_eq_right (fun c => m ((counts_t_pos w).1 c))]; simp [m]

def ratioG (w : List Op) : Bool := DeterminationMap.Wire.ratioOf (centroidG w)

def hasOwnerG (w : List Op) : Bool := decide (ownerG w ≠ .none)

def viewsG (w : List Op) : Bool × Bool × Bool :=
  (ratioG w, hasOwnerG w, ClassicalShadowsBridge.gfyViews 2 w)

def ownerOfFlag (b : Bool) : TernaryOwner := if b then .exactThirds 2 1 0 else .none

theorem ownerOfFlag_eq (w : List Op) : ownerOfFlag (hasOwnerG w) = ownerG w := by
  simp only [hasOwnerG, ownerOfFlag, ownerG, ownerOfChain_eq]
  cases (chainOf w).contains true <;> rfl

/-! ## 6. The Wire domain recomputed -/

namespace WireG
open DeterminationMap.Wire (Hist ratioOf)
open DeterminationMap.Wire (history trajectory bits tail endpoint counts len head startsD numD numT hasD splits splitGain)

def chain : Hist → List Bool := chainOf

theorem arrow_history_trajectory : Det history trajectory := DeterminationMap.Wire.arrow_history_trajectory

theorem arrow_trajectory_history : Det trajectory history := DeterminationMap.Wire.arrow_trajectory_history

theorem arrow_history_bits : Det history bits := DeterminationMap.Wire.arrow_history_bits

theorem arrow_bits_history : Det bits history := DeterminationMap.Wire.arrow_bits_history

theorem arrow_trajectory_tail : Det trajectory tail := DeterminationMap.Wire.arrow_trajectory_tail

theorem arrow_trajectory_endpoint : Det trajectory endpoint := DeterminationMap.Wire.arrow_trajectory_endpoint

theorem arrow_endpoint_counts : Det endpoint counts := DeterminationMap.Wire.arrow_endpoint_counts

theorem arrow_counts_endpoint : Det counts endpoint := DeterminationMap.Wire.arrow_counts_endpoint

theorem arrow_counts_len : Det counts len := DeterminationMap.Wire.arrow_counts_len

theorem arrow_history_head : Det history head := DeterminationMap.Wire.arrow_history_head

theorem arrow_head_startsD : Det head startsD := DeterminationMap.Wire.arrow_head_startsD

theorem arrow_counts_numD : Det counts numD := DeterminationMap.Wire.arrow_counts_numD

theorem arrow_counts_numT : Det counts numT := DeterminationMap.Wire.arrow_counts_numT

theorem arrow_numD_hasD : Det numD hasD := DeterminationMap.Wire.arrow_numD_hasD

theorem arrow_history_splits : Det history splits := DeterminationMap.Wire.arrow_history_splits

theorem arrow_splits_numD : Det splits numD := DeterminationMap.Wire.arrow_splits_numD

theorem arrow_splits_numT : Det splits numT := DeterminationMap.Wire.arrow_splits_numT

theorem arrow_counts_splitGain : Det counts splitGain := DeterminationMap.Wire.arrow_counts_splitGain

theorem arrow_splits_splitGain : Det splits splitGain := DeterminationMap.Wire.arrow_splits_splitGain

theorem arrow_history_chain : Det history chain :=
  det_of_comp (chainOf) fun _ => rfl

theorem arrow_chain_centroidG : Det chain centroidG :=
  det_of_comp (centroidOfChain) fun _ => rfl

theorem arrow_centroidG_ownerG : Det centroidG ownerG :=
  det_of_comp (ownerFromCentroid) fun w => ownerFromCentroid_eq _

theorem arrow_centroidG_ratioG : Det centroidG ratioG :=
  det_of_comp (ratioOf) fun _ => rfl

theorem arrow_history_viewsG : Det history viewsG :=
  det_of_comp (DetMapGeneral.viewsG) fun _ => rfl

theorem arrow_viewsG_ratioG : Det viewsG ratioG :=
  det_of_comp (Prod.fst) fun _ => rfl

theorem arrow_viewsG_ownerG : Det viewsG ownerG :=
  det_of_comp (fun v => ownerOfFlag v.2.1) ownerOfFlag_eq

theorem arrow_viewsG_hasD : Det viewsG hasD :=
  det_of_comp (fun v => v.2.2) fun _ => rfl

theorem sep_tail_len : tail ([.T]) = tail ([]) ∧ len ([.T]) ≠ len ([]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_ownerG : tail ([.T, .R]) = tail ([.R, .T]) ∧ ownerG ([.T, .R]) ≠ ownerG ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_ratioG : tail ([.T, .R]) = tail ([.R, .T]) ∧ ratioG ([.T, .R]) ≠ ratioG ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_startsD : tail ([.D, .T]) = tail ([.T, .D]) ∧ startsD ([.D, .T]) ≠ startsD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_numT : tail ([.T]) = tail ([.D]) ∧ numT ([.T]) ≠ numT ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_hasD : tail ([.T]) = tail ([.D]) ∧ hasD ([.T]) ≠ hasD ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_tail_splitGain : tail ([.T]) = tail ([.D]) ∧ splitGain ([.T]) ≠ splitGain ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_tail : endpoint ([.T, .B, .R]) = endpoint ([.T, .R, .B]) ∧ tail ([.T, .B, .R]) ≠ tail ([.T, .R, .B]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_ownerG : endpoint ([.T, .R]) = endpoint ([.R, .T]) ∧ ownerG ([.T, .R]) ≠ ownerG ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_ratioG : endpoint ([.T, .R]) = endpoint ([.R, .T]) ∧ ratioG ([.T, .R]) ≠ ratioG ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_startsD : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ startsD ([.D, .T]) ≠ startsD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_endpoint_splits : endpoint ([.D, .T]) = endpoint ([.T, .D]) ∧ splits ([.D, .T]) ≠ splits ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_len_numT : len ([.T]) = len ([.D]) ∧ numT ([.T]) ≠ numT ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_len_hasD : len ([.T, .R]) = len ([.D, .T]) ∧ hasD ([.T, .R]) ≠ hasD ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_len_splitGain : len ([.T, .R]) = len ([.D, .T]) ∧ splitGain ([.T, .R]) ≠ splitGain ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidG_chain : centroidG ([.T]) = centroidG ([.D, .D, .T]) ∧ chain ([.T]) ≠ chain ([.D, .D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ownerG_ratioG : ownerG ([.T]) = ownerG ([.D, .T]) ∧ ratioG ([.T]) ≠ ratioG ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ratioG_ownerG : ratioG ([.T, .R]) = ratioG ([.D, .T]) ∧ ownerG ([.T, .R]) ≠ ownerG ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_tail : head ([.T]) = head ([.T, .R]) ∧ tail ([.T]) ≠ tail ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_len : head ([.T]) = head ([.T, .R]) ∧ len ([.T]) ≠ len ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_ownerG : head ([.T]) = head ([.T, .R]) ∧ ownerG ([.T]) ≠ ownerG ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_ratioG : head ([.T]) = head ([.T, .R]) ∧ ratioG ([.T]) ≠ ratioG ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_numT : head ([.D, .D, .T]) = head ([.D]) ∧ numT ([.D, .D, .T]) ≠ numT ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_hasD : head ([.T]) = head ([.T, .D]) ∧ hasD ([.T]) ≠ hasD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_head_splitGain : head ([.D, .D, .T]) = head ([.D, .T]) ∧ splitGain ([.D, .D, .T]) ≠ splitGain ([.D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_startsD_head : startsD ([.T]) = startsD ([.R, .T]) ∧ head ([.T]) ≠ head ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_numT : numD ([.D, .T]) = numD ([.D]) ∧ numT ([.D, .T]) ≠ numT ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_splitGain : numD ([.D, .T]) = numD ([.D]) ∧ splitGain ([.D, .T]) ≠ splitGain ([.D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_hasD : numT ([.T]) = numT ([.D, .D, .T]) ∧ hasD ([.T]) ≠ hasD ([.D, .D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_splitGain : numT ([.T]) = numT ([.D, .D, .T]) ∧ splitGain ([.T]) ≠ splitGain ([.D, .D, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_tail : splits ([.T]) = splits ([.T, .R]) ∧ tail ([.T]) ≠ tail ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_len : splits ([.T]) = splits ([.T, .R]) ∧ len ([.T]) ≠ len ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ownerG : splits ([.T]) = splits ([.T, .R]) ∧ ownerG ([.T]) ≠ ownerG ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ratioG : splits ([.T]) = splits ([.T, .R]) ∧ ratioG ([.T]) ≠ ratioG ([.T, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_startsD : splits ([.D]) = splits ([.B, .D]) ∧ startsD ([.D]) ≠ startsD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splitGain_numT : splitGain ([.T]) = splitGain ([.D, .D]) ∧ numT ([.T]) ≠ numT ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splitGain_hasD : splitGain ([.T]) = splitGain ([.D, .D]) ∧ hasD ([.T]) ≠ hasD ([.D, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsG_tail : viewsG ([.T]) = viewsG ([.R, .T]) ∧ tail ([.T]) ≠ tail ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsG_len : viewsG ([.T]) = viewsG ([.R, .T]) ∧ len ([.T]) ≠ len ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsG_centroidG : viewsG ([.D]) = viewsG ([.D, .R]) ∧ centroidG ([.D]) ≠ centroidG ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsG_startsD : viewsG ([.D, .D, .T]) = viewsG ([.T, .D]) ∧ startsD ([.D, .D, .T]) ≠ startsD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsG_numD : viewsG ([.D, .D, .T]) = viewsG ([.T, .D]) ∧ numD ([.D, .D, .T]) ≠ numD ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsG_numT : viewsG ([.T, .R]) = viewsG ([.R]) ∧ numT ([.T, .R]) ≠ numT ([.R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_viewsG_splitGain : viewsG ([.D, .D, .T]) = viewsG ([.T, .D]) ∧ splitGain ([.D, .D, .T]) ≠ splitGain ([.T, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chain_tail : chain ([.T]) = chain ([.R, .T]) ∧ tail ([.T]) ≠ tail ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chain_len : chain ([.T]) = chain ([.R, .T]) ∧ len ([.T]) ≠ len ([.R, .T]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chain_startsD : chain ([.D]) = chain ([.B, .D]) ∧ startsD ([.D]) ≠ startsD ([.B, .D]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chain_numT : chain ([.T, .R]) = chain ([.R]) ∧ numT ([.T, .R]) ≠ numT ([.R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chain_hasD : chain ([.T, .R]) = chain ([.D, .R]) ∧ hasD ([.T, .R]) ≠ hasD ([.D, .R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chain_splitGain : chain ([.T, .R]) = chain ([.R]) ∧ splitGain ([.T, .R]) ≠ splitGain ([.R]) :=
  ⟨by decide +kernel, by decide +kernel⟩

def nodes (i : Fin 19) : Node (Hist) :=
  [node history, node trajectory, node bits, node tail, node endpoint, node counts, node len, node centroidG, node ownerG, node ratioG, node head, node startsD, node numD, node numT, node hasD, node splits, node splitGain, node viewsG, node chain].getD i (node history)

def edges : List (Fin 19 × Fin 19) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (1, 4), (4, 5), (5, 4), (5, 6), (0, 10), (10, 11), (5, 12), (5, 13), (12, 14), (0, 15), (15, 12), (15, 13), (5, 16), (15, 16), (0, 18), (18, 7), (7, 8), (7, 9), (0, 17), (17, 9), (17, 8), (17, 14)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_history_trajectory, arrow_trajectory_history, arrow_history_bits, arrow_bits_history, arrow_trajectory_tail, arrow_trajectory_endpoint, arrow_endpoint_counts, arrow_counts_endpoint, arrow_counts_len, arrow_history_head, arrow_head_startsD, arrow_counts_numD, arrow_counts_numT, arrow_numD_hasD, arrow_history_splits, arrow_splits_numD, arrow_splits_numT, arrow_counts_splitGain, arrow_splits_splitGain, arrow_history_chain, arrow_chain_centroidG, arrow_centroidG_ownerG, arrow_centroidG_ratioG, arrow_history_viewsG, arrow_viewsG_ratioG, arrow_viewsG_ownerG, arrow_viewsG_hasD⟩

def seps : List (Sep (Hist) 19) := [
  ⟨3, 6, [.T], []⟩,
  ⟨3, 8, [.T, .R], [.R, .T]⟩,
  ⟨3, 9, [.T, .R], [.R, .T]⟩,
  ⟨3, 11, [.D, .T], [.T, .D]⟩,
  ⟨3, 13, [.T], [.D]⟩,
  ⟨3, 14, [.T], [.D]⟩,
  ⟨3, 16, [.T], [.D]⟩,
  ⟨4, 3, [.T, .B, .R], [.T, .R, .B]⟩,
  ⟨4, 8, [.T, .R], [.R, .T]⟩,
  ⟨4, 9, [.T, .R], [.R, .T]⟩,
  ⟨4, 11, [.D, .T], [.T, .D]⟩,
  ⟨4, 15, [.D, .T], [.T, .D]⟩,
  ⟨6, 13, [.T], [.D]⟩,
  ⟨6, 14, [.T, .R], [.D, .T]⟩,
  ⟨6, 16, [.T, .R], [.D, .T]⟩,
  ⟨7, 18, [.T], [.D, .D, .T]⟩,
  ⟨8, 9, [.T], [.D, .T]⟩,
  ⟨9, 8, [.T, .R], [.D, .T]⟩,
  ⟨10, 3, [.T], [.T, .R]⟩,
  ⟨10, 6, [.T], [.T, .R]⟩,
  ⟨10, 8, [.T], [.T, .R]⟩,
  ⟨10, 9, [.T], [.T, .R]⟩,
  ⟨10, 13, [.D, .D, .T], [.D]⟩,
  ⟨10, 14, [.T], [.T, .D]⟩,
  ⟨10, 16, [.D, .D, .T], [.D, .T]⟩,
  ⟨11, 10, [.T], [.R, .T]⟩,
  ⟨12, 13, [.D, .T], [.D]⟩,
  ⟨12, 16, [.D, .T], [.D]⟩,
  ⟨13, 14, [.T], [.D, .D, .T]⟩,
  ⟨13, 16, [.T], [.D, .D, .T]⟩,
  ⟨15, 3, [.T], [.T, .R]⟩,
  ⟨15, 6, [.T], [.T, .R]⟩,
  ⟨15, 8, [.T], [.T, .R]⟩,
  ⟨15, 9, [.T], [.T, .R]⟩,
  ⟨15, 11, [.D], [.B, .D]⟩,
  ⟨16, 13, [.T], [.D, .D]⟩,
  ⟨16, 14, [.T], [.D, .D]⟩,
  ⟨17, 3, [.T], [.R, .T]⟩,
  ⟨17, 6, [.T], [.R, .T]⟩,
  ⟨17, 7, [.D], [.D, .R]⟩,
  ⟨17, 11, [.D, .D, .T], [.T, .D]⟩,
  ⟨17, 12, [.D, .D, .T], [.T, .D]⟩,
  ⟨17, 13, [.T, .R], [.R]⟩,
  ⟨17, 16, [.D, .D, .T], [.T, .D]⟩,
  ⟨18, 3, [.T], [.R, .T]⟩,
  ⟨18, 6, [.T], [.R, .T]⟩,
  ⟨18, 11, [.D], [.B, .D]⟩,
  ⟨18, 13, [.T, .R], [.R]⟩,
  ⟨18, 14, [.T, .R], [.D, .R]⟩,
  ⟨18, 16, [.T, .R], [.R]⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_tail_len, sep_tail_ownerG, sep_tail_ratioG, sep_tail_startsD, sep_tail_numT, sep_tail_hasD, sep_tail_splitGain, sep_endpoint_tail, sep_endpoint_ownerG, sep_endpoint_ratioG, sep_endpoint_startsD, sep_endpoint_splits, sep_len_numT, sep_len_hasD, sep_len_splitGain, sep_centroidG_chain, sep_ownerG_ratioG, sep_ratioG_ownerG, sep_head_tail, sep_head_len, sep_head_ownerG, sep_head_ratioG, sep_head_numT, sep_head_hasD, sep_head_splitGain, sep_startsD_head, sep_numD_numT, sep_numD_splitGain, sep_numT_hasD, sep_numT_splitGain, sep_splits_tail, sep_splits_len, sep_splits_ownerG, sep_splits_ratioG, sep_splits_startsD, sep_splitGain_numT, sep_splitGain_hasD, sep_viewsG_tail, sep_viewsG_len, sep_viewsG_centroidG, sep_viewsG_startsD, sep_viewsG_numD, sep_viewsG_numT, sep_viewsG_splitGain, sep_chain_tail, sep_chain_len, sep_chain_startsD, sep_chain_numT, sep_chain_hasD, sep_chain_splitGain⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 19)) := [
  [0, 1, 2, 1, 1, 1, 1, 18, 17, 17, 10, 10, 15, 15, 17, 15, 15, 17, 18],
  [0, 1, 0, 3, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 0, 0, 4, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 4, 4, 5, 5, 5, 4, 5, 4, 4],
  [5, 5, 5, 5, 4, 5, 6, 5, 5, 5, 5, 5, 12, 13, 12, 5, 16, 5, 5],
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 10, 10, 10, 10, 10, 10, 10],
  [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 14, 12, 12, 12, 12],
  [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
  [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14],
  [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 12, 13, 12, 15, 16, 15, 15],
  [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16],
  [17, 17, 17, 17, 17, 17, 17, 17, 8, 9, 17, 17, 17, 17, 14, 17, 17, 17, 17],
  [18, 18, 18, 18, 18, 18, 18, 7, 7, 7, 18, 18, 18, 18, 18, 18, 18, 18, 18]]

def dists : List (List ℕ) := [
  [0, 1, 1, 2, 2, 3, 4, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1],
  [1, 0, 2, 1, 1, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [1, 2, 0, 3, 3, 4, 5, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 2, 3, 0, 2, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 3, 5, 4, 5, 4, 6, 1, 1],
  [7, 7, 7, 7, 0, 0, 0, 8, 8, 9, 10, 10, 0, 0, 0, 11, 0, 8, 8],
  [7, 7, 7, 7, 0, 0, 0, 8, 8, 9, 10, 10, 0, 0, 0, 11, 0, 8, 8],
  [7, 7, 7, 7, 12, 12, 0, 8, 8, 9, 10, 10, 13, 12, 13, 11, 14, 8, 8],
  [15, 15, 15, 44, 45, 45, 45, 0, 0, 0, 46, 46, 48, 47, 48, 47, 49, 48, 15],
  [15, 15, 15, 37, 38, 38, 38, 16, 0, 16, 40, 40, 41, 42, 48, 41, 43, 16, 15],
  [15, 15, 15, 37, 38, 38, 38, 17, 17, 0, 40, 40, 41, 42, 48, 41, 43, 17, 15],
  [18, 18, 18, 18, 19, 19, 19, 20, 20, 21, 0, 0, 23, 22, 23, 22, 24, 20, 20],
  [18, 18, 18, 18, 19, 19, 19, 20, 20, 21, 25, 0, 23, 22, 23, 22, 24, 20, 20],
  [7, 7, 7, 7, 26, 26, 31, 8, 8, 9, 10, 10, 0, 26, 0, 11, 27, 8, 8],
  [7, 7, 7, 7, 28, 28, 31, 8, 8, 9, 10, 10, 28, 0, 28, 11, 29, 8, 8],
  [7, 7, 7, 7, 26, 26, 31, 8, 8, 9, 10, 10, 41, 26, 0, 11, 27, 8, 8],
  [30, 30, 30, 30, 31, 31, 31, 32, 32, 33, 34, 34, 0, 0, 0, 0, 0, 32, 32],
  [7, 7, 7, 7, 31, 31, 31, 8, 8, 9, 10, 10, 36, 35, 36, 11, 0, 8, 8],
  [37, 37, 37, 37, 38, 38, 38, 39, 0, 0, 40, 40, 41, 42, 0, 41, 43, 0, 39],
  [44, 44, 44, 44, 45, 45, 45, 0, 0, 0, 46, 46, 48, 47, 48, 47, 49, 48, 0]]

def matrix (i j : Fin 19) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 19) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


/-! ### Joins and key findings -/

theorem trajectory_upper_bound : Det trajectory (both centroidG ownerG) :=
  (det_both_iff _ _ _).2 ⟨fun x y h => congrArg centroidG (DeterminationMap.Wire.arrow_trajectory_history x y h),
    fun x y h => congrArg ownerG (DeterminationMap.Wire.arrow_trajectory_history x y h)⟩

/-- The trajectory is still not the join of centroid and owner. -/
theorem trajectory_not_join : ¬ IsJoin trajectory centroidG ownerG := fun h =>
  not_det_of_pair (A := both centroidG ownerG) (B := trajectory) [.T] [.D, .D, .T]
    (by decide +kernel) (by decide) h.2

theorem centroid_is_join : IsJoin centroidG centroidG ownerG :=
  ⟨(det_both_iff _ _ _).2 ⟨det_refl _, arrow_centroidG_ownerG⟩, det_of_comp Prod.fst fun _ => rfl⟩

theorem centroid_det_owner : Det centroidG ownerG := arrow_centroidG_ownerG

theorem owner_not_det_centroid : ¬ Det ownerG centroidG :=
  not_det_of_pair [.D] [.D, .D] (by decide +kernel) (by decide +kernel)

theorem counts_not_det_owner : ¬ Det counts ownerG :=
  not_det_of_pair [.T, .R] [.R, .T] (by decide) (by decide +kernel)

/-- The same separation with legal words only. -/
theorem counts_not_det_owner_legal :
    legal [.T, .D, .R] = true ∧ legal [.D, .T, .R] = true ∧ ¬ Det counts ownerG :=
  ⟨by decide, by decide, not_det_of_pair [.T, .D, .R] [.D, .T, .R] (by decide) (by decide +kernel)⟩

theorem ratio_not_det_owner : ¬ Det ratioG ownerG :=
  not_det_of_pair [.D, .D] [.T] (by decide +kernel) (by decide +kernel)

theorem centroid_not_det_history_on_witnesses :
    ¬ Det (fun i => centroidG (ClassicalShadowsBridge.gfyHist i)) ClassicalShadowsBridge.gfyHist :=
  not_det_of_pair 0 1 (by decide +kernel) (by decide)

theorem centroid_hasD_views : Det (both centroidG hasD) viewsG :=
  det_of_comp (fun p => (ratioOf p.1, decide (ownerFromCentroid p.1 ≠ .none), p.2)) fun w => by
    change (_, decide (ownerFromCentroid (centroidOfChain (chainOf w)) ≠ .none), _) = _
    rw [ownerFromCentroid_eq]; rfl

theorem counts_centroid_not_history : ¬ Det (both counts centroidG) history :=
  not_det_of_pair [.D, .B] [.B, .D] (by decide +kernel) (by decide)

/-! ### Relation to the table nodes -/

theorem centroidG_not_det_table : ¬ Det centroidG DeterminationMap.Wire.centroid :=
  not_det_of_pair [.D, .B] [.D] (by decide +kernel) (by decide)

theorem table_not_det_centroidG : ¬ Det DeterminationMap.Wire.centroid centroidG :=
  not_det_of_pair [.D] [.R] rfl (by decide +kernel)

theorem ownerG_not_det_table : ¬ Det ownerG DeterminationMap.Wire.owner :=
  not_det_of_pair [.T] [.T, .T] (by decide +kernel) (by decide)

theorem table_not_det_ownerG : ¬ Det DeterminationMap.Wire.owner ownerG :=
  not_det_of_pair [.T, .T] [] rfl (by decide +kernel)

end WireG

namespace LegalG

abbrev W := {w : List Op // legal w = true}

def history : W → List Op := fun w => DeterminationMap.Wire.history w.1
def counts : W → Vec4 := fun w => DeterminationMap.Wire.counts w.1
def numD : W → ℤ := fun w => DeterminationMap.Wire.numD w.1
def numT : W → ℤ := fun w => DeterminationMap.Wire.numT w.1
def hasD : W → Bool := fun w => DeterminationMap.Wire.hasD w.1
def splits : W → List Op := fun w => DeterminationMap.Wire.splits w.1
def chain : W → List Bool := fun w => chainOf w.1
def centroidG : W → Weight3 := fun w => DetMapGeneral.centroidG w.1
def ownerG : W → TernaryOwner := fun w => DetMapGeneral.ownerG w.1
def ratioG : W → Bool := fun w => DetMapGeneral.ratioG w.1

theorem arrow_counts_numD : Det counts numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numD

theorem arrow_counts_numT : Det counts numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numT

theorem arrow_numD_hasD : Det numD hasD := det_restrict Subtype.val DeterminationMap.Wire.arrow_numD_hasD

theorem arrow_splits_numD : Det splits numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_splits_numD

theorem arrow_splits_numT : Det splits numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_splits_numT

theorem arrow_chain_centroidG : Det chain centroidG :=
  det_of_comp (centroidOfChain) fun _ => rfl

theorem arrow_centroidG_ownerG : Det centroidG ownerG :=
  det_of_comp (ownerFromCentroid) fun w => ownerFromCentroid_eq _

theorem arrow_centroidG_ratioG : Det centroidG ratioG :=
  det_of_comp (DeterminationMap.Wire.ratioOf) fun _ => rfl

theorem arrow_history_counts : Det history counts :=
  det_of_comp (countVec) fun _ => rfl

theorem arrow_history_splits : Det history splits :=
  det_of_comp (DeterminationMap.Wire.splitsOf) fun _ => rfl

theorem arrow_history_chain : Det history chain :=
  det_of_comp (chainOf) fun _ => rfl

theorem sep_counts_splits : counts (⟨[.D, .T], rfl⟩) = counts (⟨[.T, .D], rfl⟩) ∧ splits (⟨[.D, .T], rfl⟩) ≠ splits (⟨[.T, .D], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_counts_ownerG : counts (⟨[.D, .T, .R], rfl⟩) = counts (⟨[.D, .R, .T], rfl⟩) ∧ ownerG (⟨[.D, .T, .R], rfl⟩) ≠ ownerG (⟨[.D, .R, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_counts_ratioG : counts (⟨[.D, .T], rfl⟩) = counts (⟨[.T, .D], rfl⟩) ∧ ratioG (⟨[.D, .T], rfl⟩) ≠ ratioG (⟨[.T, .D], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_numT : numD (⟨[.D, .T], rfl⟩) = numD (⟨[.D], rfl⟩) ∧ numT (⟨[.D, .T], rfl⟩) ≠ numT (⟨[.D], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_hasD : numT (⟨[.T], rfl⟩) = numT (⟨[.D, .D, .T], rfl⟩) ∧ hasD (⟨[.T], rfl⟩) ≠ hasD (⟨[.D, .D, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_hasD_numD : hasD (⟨[.D, .D, .T], rfl⟩) = hasD (⟨[.D, .T], rfl⟩) ∧ numD (⟨[.D, .D, .T], rfl⟩) ≠ numD (⟨[.D, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_counts : splits (⟨[.T], rfl⟩) = splits (⟨[.T, .R], rfl⟩) ∧ counts (⟨[.T], rfl⟩) ≠ counts (⟨[.T, .R], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ownerG : splits (⟨[.T], rfl⟩) = splits (⟨[.T, .R], rfl⟩) ∧ ownerG (⟨[.T], rfl⟩) ≠ ownerG (⟨[.T, .R], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_splits_ratioG : splits (⟨[.T], rfl⟩) = splits (⟨[.T, .R], rfl⟩) ∧ ratioG (⟨[.T], rfl⟩) ≠ ratioG (⟨[.T, .R], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chain_numT : chain (⟨[.T, .R], rfl⟩) = chain (⟨[], rfl⟩) ∧ numT (⟨[.T, .R], rfl⟩) ≠ numT (⟨[], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_chain_hasD : chain (⟨[.T, .R], rfl⟩) = chain (⟨[.D, .R], rfl⟩) ∧ hasD (⟨[.T, .R], rfl⟩) ≠ hasD (⟨[.D, .R], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidG_chain : centroidG (⟨[.T], rfl⟩) = centroidG (⟨[.D, .D, .T], rfl⟩) ∧ chain (⟨[.T], rfl⟩) ≠ chain (⟨[.D, .D, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ownerG_ratioG : ownerG (⟨[.T], rfl⟩) = ownerG (⟨[.D, .T], rfl⟩) ∧ ratioG (⟨[.T], rfl⟩) ≠ ratioG (⟨[.D, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ratioG_ownerG : ratioG (⟨[.T, .R], rfl⟩) = ratioG (⟨[.D, .T], rfl⟩) ∧ ownerG (⟨[.T, .R], rfl⟩) ≠ ownerG (⟨[.D, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

def nodes (i : Fin 10) : Node (W) :=
  [node history, node counts, node numD, node numT, node hasD, node splits, node chain, node centroidG, node ownerG, node ratioG].getD i (node history)

def edges : List (Fin 10 × Fin 10) := [(1, 2), (1, 3), (2, 4), (5, 2), (5, 3), (6, 7), (7, 8), (7, 9), (0, 1), (0, 5), (0, 6)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_counts_numD, arrow_counts_numT, arrow_numD_hasD, arrow_splits_numD, arrow_splits_numT, arrow_chain_centroidG, arrow_centroidG_ownerG, arrow_centroidG_ratioG, arrow_history_counts, arrow_history_splits, arrow_history_chain⟩

def seps : List (Sep (W) 10) := [
  ⟨1, 5, ⟨[.D, .T], rfl⟩, ⟨[.T, .D], rfl⟩⟩,
  ⟨1, 8, ⟨[.D, .T, .R], rfl⟩, ⟨[.D, .R, .T], rfl⟩⟩,
  ⟨1, 9, ⟨[.D, .T], rfl⟩, ⟨[.T, .D], rfl⟩⟩,
  ⟨2, 3, ⟨[.D, .T], rfl⟩, ⟨[.D], rfl⟩⟩,
  ⟨3, 4, ⟨[.T], rfl⟩, ⟨[.D, .D, .T], rfl⟩⟩,
  ⟨4, 2, ⟨[.D, .D, .T], rfl⟩, ⟨[.D, .T], rfl⟩⟩,
  ⟨5, 1, ⟨[.T], rfl⟩, ⟨[.T, .R], rfl⟩⟩,
  ⟨5, 8, ⟨[.T], rfl⟩, ⟨[.T, .R], rfl⟩⟩,
  ⟨5, 9, ⟨[.T], rfl⟩, ⟨[.T, .R], rfl⟩⟩,
  ⟨6, 3, ⟨[.T, .R], rfl⟩, ⟨[], rfl⟩⟩,
  ⟨6, 4, ⟨[.T, .R], rfl⟩, ⟨[.D, .R], rfl⟩⟩,
  ⟨7, 6, ⟨[.T], rfl⟩, ⟨[.D, .D, .T], rfl⟩⟩,
  ⟨8, 9, ⟨[.T], rfl⟩, ⟨[.D, .T], rfl⟩⟩,
  ⟨9, 8, ⟨[.T, .R], rfl⟩, ⟨[.D, .T], rfl⟩⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_counts_splits, sep_counts_ownerG, sep_counts_ratioG, sep_numD_numT, sep_numT_hasD, sep_hasD_numD, sep_splits_counts, sep_splits_ownerG, sep_splits_ratioG, sep_chain_numT, sep_chain_hasD, sep_centroidG_chain, sep_ownerG_ratioG, sep_ratioG_ownerG⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false, false, false, false],
  [false, false, true, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false],
  [false, false, true, true, true, true, false, false, false, false],
  [false, false, false, false, false, false, true, true, true, true],
  [false, false, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 10)) := [
  [0, 1, 1, 1, 1, 5, 6, 6, 6, 6],
  [1, 1, 2, 3, 2, 1, 1, 1, 1, 1],
  [2, 2, 2, 2, 4, 2, 2, 2, 2, 2],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  [5, 5, 2, 3, 2, 5, 5, 5, 5, 5],
  [6, 6, 6, 6, 6, 6, 6, 7, 7, 7],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 9],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]

def dists : List (List ℕ) := [
  [0, 1, 2, 2, 3, 1, 1, 2, 3, 3],
  [0, 0, 1, 1, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 2],
  [0, 3, 0, 3, 0, 0, 1, 1, 1, 2],
  [0, 4, 4, 0, 4, 0, 1, 1, 1, 2],
  [0, 3, 5, 3, 0, 0, 1, 1, 1, 2],
  [6, 6, 0, 0, 0, 0, 7, 7, 7, 8],
  [9, 9, 10, 9, 10, 9, 0, 0, 0, 0],
  [9, 9, 10, 9, 10, 9, 11, 0, 0, 0],
  [9, 9, 10, 9, 10, 9, 11, 12, 0, 12],
  [9, 9, 10, 9, 10, 9, 11, 13, 13, 0]]

def matrix (i j : Fin 10) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 10) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


theorem history_not_join : ¬ IsJoin history centroidG ownerG := fun h =>
  not_det_of_pair (A := both centroidG ownerG) (B := history) ⟨[.T], rfl⟩ ⟨[.D, .D, .T], rfl⟩
    (by decide +kernel) (by decide) h.2

theorem centroid_is_join : IsJoin centroidG centroidG ownerG :=
  ⟨(det_both_iff _ _ _).2 ⟨det_refl _, arrow_centroidG_ownerG⟩, det_of_comp Prod.fst fun _ => rfl⟩

end LegalG

namespace SplitG

abbrev W := {w : List Op // onlySplits w = true}

def history : W → List Op := fun w => DeterminationMap.Wire.history w.1
def counts : W → Vec4 := fun w => DeterminationMap.Wire.counts w.1
def numD : W → ℤ := fun w => DeterminationMap.Wire.numD w.1
def numT : W → ℤ := fun w => DeterminationMap.Wire.numT w.1
def hasD : W → Bool := fun w => DeterminationMap.Wire.hasD w.1
def splits : W → List Op := fun w => DeterminationMap.Wire.splits w.1
def chain : W → List Bool := fun w => chainOf w.1
def centroidG : W → Weight3 := fun w => DetMapGeneral.centroidG w.1
def ownerG : W → TernaryOwner := fun w => DetMapGeneral.ownerG w.1
def ratioG : W → Bool := fun w => DetMapGeneral.ratioG w.1

theorem arrow_counts_numD : Det counts numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numD

theorem arrow_counts_numT : Det counts numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_counts_numT

theorem arrow_numD_hasD : Det numD hasD := det_restrict Subtype.val DeterminationMap.Wire.arrow_numD_hasD

theorem arrow_splits_numD : Det splits numD := det_restrict Subtype.val DeterminationMap.Wire.arrow_splits_numD

theorem arrow_splits_numT : Det splits numT := det_restrict Subtype.val DeterminationMap.Wire.arrow_splits_numT

theorem arrow_chain_centroidG : Det chain centroidG :=
  det_of_comp (centroidOfChain) fun _ => rfl

theorem arrow_centroidG_ownerG : Det centroidG ownerG :=
  det_of_comp (ownerFromCentroid) fun w => ownerFromCentroid_eq _

theorem arrow_centroidG_ratioG : Det centroidG ratioG :=
  det_of_comp (DeterminationMap.Wire.ratioOf) fun _ => rfl

theorem arrow_history_chain : Det history chain :=
  det_of_comp (chainOf) fun _ => rfl

theorem arrow_chain_history : Det chain history :=
  det_of_comp (List.map fun t => if t then Op.T else Op.D) fun w => by
    change List.map _ (chainOf w.1) = w.1
    rw [chainOf_splits w.1 w.2]
    have key : ∀ v : List Op, onlySplits v = true →
        (v.map fun o => decide (o = .T)).map (fun t => if t then Op.T else Op.D) = v := by
      intro v; induction v with
      | nil => intro _; rfl
      | cons o v ih =>
        intro h
        simp only [onlySplits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h.1 with rfl | rfl <;> simp [ih h.2]
    exact key w.1 w.2

theorem arrow_history_counts : Det history counts :=
  det_of_comp (countVec) fun _ => rfl

theorem arrow_history_splits : Det history splits :=
  det_of_comp (DeterminationMap.Wire.splitsOf) fun _ => rfl

theorem arrow_splits_history : Det splits history :=
  det_of_comp (id) fun w => by
    change DeterminationMap.Wire.splitsOf w.1 = w.1
    exact List.filter_eq_self.2 (List.all_eq_true.1 w.2)

theorem arrow_numT_ownerG : Det numT ownerG :=
  det_of_comp (fun t => if 0 < t then .exactThirds 2 1 0 else .none) fun w => owner_of_splits w.1 w.2

theorem sep_counts_ratioG : counts (⟨[.D, .T], rfl⟩) = counts (⟨[.T, .D], rfl⟩) ∧ ratioG (⟨[.D, .T], rfl⟩) ≠ ratioG (⟨[.T, .D], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numD_ownerG : numD (⟨[.D, .T], rfl⟩) = numD (⟨[.D], rfl⟩) ∧ ownerG (⟨[.D, .T], rfl⟩) ≠ ownerG (⟨[.D], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_numT_hasD : numT (⟨[.T], rfl⟩) = numT (⟨[.D, .D, .T], rfl⟩) ∧ hasD (⟨[.T], rfl⟩) ≠ hasD (⟨[.D, .D, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_hasD_numD : hasD (⟨[.D, .D, .T], rfl⟩) = hasD (⟨[.D, .T], rfl⟩) ∧ numD (⟨[.D, .D, .T], rfl⟩) ≠ numD (⟨[.D, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidG_numT : centroidG (⟨[.T], rfl⟩) = centroidG (⟨[.T, .T], rfl⟩) ∧ numT (⟨[.T], rfl⟩) ≠ numT (⟨[.T, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_centroidG_hasD : centroidG (⟨[.T], rfl⟩) = centroidG (⟨[.D, .D, .T], rfl⟩) ∧ hasD (⟨[.T], rfl⟩) ≠ hasD (⟨[.D, .D, .T], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sep_ratioG_ownerG : ratioG (⟨[.D, .T], rfl⟩) = ratioG (⟨[.D], rfl⟩) ∧ ownerG (⟨[.D, .T], rfl⟩) ≠ ownerG (⟨[.D], rfl⟩) :=
  ⟨by decide +kernel, by decide +kernel⟩

def nodes (i : Fin 10) : Node (W) :=
  [node history, node counts, node numD, node numT, node hasD, node splits, node chain, node centroidG, node ownerG, node ratioG].getD i (node history)

def edges : List (Fin 10 × Fin 10) := [(1, 2), (1, 3), (2, 4), (5, 2), (5, 3), (6, 7), (7, 8), (7, 9), (0, 6), (6, 0), (0, 1), (0, 5), (5, 0), (3, 8)]

theorem edges_ok : ∀ e ∈ edges, (nodes e.1).Det (nodes e.2) := by
  simp only [edges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨arrow_counts_numD, arrow_counts_numT, arrow_numD_hasD, arrow_splits_numD, arrow_splits_numT, arrow_chain_centroidG, arrow_centroidG_ownerG, arrow_centroidG_ratioG, arrow_history_chain, arrow_chain_history, arrow_history_counts, arrow_history_splits, arrow_splits_history, arrow_numT_ownerG⟩

def seps : List (Sep (W) 10) := [
  ⟨1, 9, ⟨[.D, .T], rfl⟩, ⟨[.T, .D], rfl⟩⟩,
  ⟨2, 8, ⟨[.D, .T], rfl⟩, ⟨[.D], rfl⟩⟩,
  ⟨3, 4, ⟨[.T], rfl⟩, ⟨[.D, .D, .T], rfl⟩⟩,
  ⟨4, 2, ⟨[.D, .D, .T], rfl⟩, ⟨[.D, .T], rfl⟩⟩,
  ⟨7, 3, ⟨[.T], rfl⟩, ⟨[.T, .T], rfl⟩⟩,
  ⟨7, 4, ⟨[.T], rfl⟩, ⟨[.D, .D, .T], rfl⟩⟩,
  ⟨9, 8, ⟨[.D, .T], rfl⟩, ⟨[.D], rfl⟩⟩]

theorem seps_ok : ∀ s ∈ seps, s.Holds nodes := by
  simp only [seps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sep_counts_ratioG, sep_numD_ownerG, sep_numT_hasD, sep_hasD_numD, sep_centroidG_numT, sep_centroidG_hasD, sep_ratioG_ownerG⟩

def table : List (List Bool) := [
  [true, true, true, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false, false, true, false],
  [false, false, true, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, true, false],
  [false, false, false, false, true, false, false, false, false, false],
  [true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, true]]

def hops : List (List (Fin 10)) := [
  [0, 1, 1, 1, 1, 5, 6, 6, 1, 6],
  [1, 1, 2, 3, 2, 1, 1, 1, 3, 1],
  [2, 2, 2, 2, 4, 2, 2, 2, 2, 2],
  [3, 3, 3, 3, 3, 3, 3, 3, 8, 3],
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  [0, 0, 2, 3, 2, 5, 0, 0, 3, 0],
  [0, 0, 0, 0, 0, 0, 6, 7, 7, 7],
  [7, 7, 7, 7, 7, 7, 7, 7, 8, 9],
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]

def dists : List (List ℕ) := [
  [0, 1, 2, 2, 3, 1, 1, 2, 3, 3],
  [0, 0, 1, 1, 2, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 1, 1, 2, 0, 2, 3, 2, 4],
  [1, 2, 3, 3, 4, 2, 0, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def wits : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
  [0, 2, 2, 0, 2, 0, 0, 0, 0, 0],
  [0, 1, 3, 1, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4, 4, 5, 4, 5, 4, 4, 0, 0, 0],
  [0, 2, 2, 4, 2, 0, 0, 0, 0, 0],
  [4, 4, 5, 4, 5, 4, 4, 6, 6, 0]]

def matrix (i j : Fin 10) : Bool := cell table false i j

/-- Every cell of the matrix is correct, and every non-arrow cell has an explicit pair. -/
theorem matrix_sound (i j : Fin 10) :
    (matrix i j = true ↔ (nodes i).Det (nodes j)) ∧
      (matrix i j = false → ∃ s ∈ seps, (nodes i).read s.x = (nodes i).read s.y ∧
        (nodes j).read s.x ≠ (nodes j).read s.y) :=
  check_sound nodes edges seps matrix (cell hops 0) (cell dists 0) (cell wits 0) edges_ok seps_ok
    (by decide +kernel) i j


theorem history_not_join : ¬ IsJoin history centroidG ownerG := fun h =>
  not_det_of_pair (A := both centroidG ownerG) (B := history) ⟨[.T], rfl⟩ ⟨[.D, .D, .T], rfl⟩
    (by decide +kernel) (by decide) h.2

theorem centroid_is_join : IsJoin centroidG centroidG ownerG :=
  ⟨(det_both_iff _ _ _).2 ⟨det_refl _, arrow_centroidG_ownerG⟩, det_of_comp Prod.fst fun _ => rfl⟩

end SplitG

/-! ## 7. Cells that changed relative to the table version -/

/-- Cells (i, j) among the first 18 nodes of WireG, which sit in the same slots as in
DeterminationMap.Wire, whose value changed. -/
def changed : List (Fin 18 × Fin 18) := [(4, 8), (5, 8)]

def diffOK : Bool := (List.finRange 18).all fun i => (List.finRange 18).all fun j =>
  changed.contains (i, j) == (DeterminationMap.Wire.matrix i j != WireG.matrix i.castSucc j.castSucc)

theorem changed_exact (i j : Fin 18) :
    (i, j) ∈ changed ↔ DeterminationMap.Wire.matrix i j ≠ WireG.matrix i.castSucc j.castSucc := by
  have h : diffOK = true := by decide +kernel
  simp only [diffOK, List.all_eq_true, beq_iff_eq] at h
  have := h i (List.mem_finRange i) j (List.mem_finRange j)
  rw [← List.contains_iff_mem, this]; simp

end DetMapGeneral
