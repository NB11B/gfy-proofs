import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge 2: the shortest word is a shortest route

Formalizes Theorem 1 of N. J. Bocker's "Ontology from First Principles / Four
Shadow Operators" (rev. 04, p. 3) as a shortest-path statement on the leaf-count
graph, and extends it to weighted moves. Lean 4.34.1, Mathlib d13f23b.

## What is reused from gfy-proofs (commit e6ff02a)
Op, Vec4, Vec4.zero, Vec4.add, Vec4.basis and countVec are copied unchanged
from formal-math/ShadowsSpace001Coupling.lean. gfy's Op carries no leaf-count
semantics, and no leaf-count or shortest-word definition was found in gfy, so
the semantics 1 + d + 2t is written here from the paper. Split is the D/T part
of Op, embedded back by Split.toOp, and leaves_eq_countVec ties the count to
gfy's countVec.

## Simplifications
* Only the leaf count is tracked. Addresses, tree shape, the terminating B byte,
  Return, and the signed two-seed interface are not modelled.
* The graph is directed (forward splits only), so dist is a directed distance:
  it is meaningful only for a ≤ b. symDist is an added symmetrization, not a
  claim that backward moves exist.
* Weighted costs are positive reals. The optimality proofs do not need
  positivity; it is kept as stated in the brief.
-/

namespace ShortestRouteBridge

/-! ## Ported from gfy-proofs ShadowsSpace001Coupling.lean -/

inductive Op where
  | D | T | B | R
  deriving DecidableEq, Repr, BEq

structure Vec4 where
  d : Int
  t : Int
  b : Int
  r : Int
  deriving DecidableEq, Repr, BEq

namespace Vec4

def zero : Vec4 := ⟨0, 0, 0, 0⟩
def add (u v : Vec4) : Vec4 := ⟨u.d + v.d, u.t + v.t, u.b + v.b, u.r + v.r⟩

def basis : Op → Vec4
  | .D => ⟨1, 0, 0, 0⟩
  | .T => ⟨0, 1, 0, 0⟩
  | .B => ⟨0, 0, 1, 0⟩
  | .R => ⟨0, 0, 0, 1⟩

end Vec4

def countVec : List Op → Vec4
  | [] => Vec4.zero
  | a :: rest => Vec4.add (Vec4.basis a) (countVec rest)

/-! ## (a) Words and paths -/

/-- The forward splits of Op. -/
inductive Split where
  | D | T
  deriving DecidableEq, Repr

def Split.toOp : Split → Op
  | .D => .D
  | .T => .T

def Split.ofOp? : Op → Option Split
  | .D => some .D
  | .T => some .T
  | .B => none
  | .R => none

theorem Split.ofOp?_toOp (s : Split) : Split.ofOp? s.toOp = some s := by
  cases s <;> rfl

theorem Split.toOp_of_ofOp? {o : Op} {s : Split} (h : Split.ofOp? o = some s) : s.toOp = o := by
  cases o <;> simp [Split.ofOp?] at h <;> subst h <;> rfl

/-- Leaves added by one split. -/
def Split.gain : Split → ℕ
  | .D => 1
  | .T => 2

abbrev Word := List Split

/-- Total leaves added by a word. -/
def gain : Word → ℕ
  | [] => 0
  | s :: w => s.gain + gain w

/-- Leaf count after running w from a. -/
def run (a : ℕ) (w : Word) : ℕ := a + gain w

/-- Leaf count of a word run from the seed. -/
def leaves (w : Word) : ℕ := run 1 w

def nD : Word → ℕ
  | [] => 0
  | .D :: w => nD w + 1
  | .T :: w => nD w

def nT : Word → ℕ
  | [] => 0
  | .D :: w => nT w
  | .T :: w => nT w + 1

theorem gain_eq (w : Word) : gain w = nD w + 2 * nT w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp only [gain, nD, nT, Split.gain] <;> omega

theorem length_eq (w : Word) : w.length = nD w + nT w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp only [List.length_cons, nD, nT] <;> omega

/-- The paper's formula: d doubles and t triples give 1 + d + 2t leaves. -/
theorem leaves_eq (w : Word) : leaves w = 1 + nD w + 2 * nT w := by
  unfold leaves run; rw [gain_eq]; omega

theorem gain_eq_countVec (w : Word) :
    (gain w : ℤ) = (countVec (w.map Split.toOp)).d + 2 * (countVec (w.map Split.toOp)).t := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s <;> simp only [gain, Split.gain, Split.toOp, List.map_cons, countVec, Vec4.add,
      Vec4.basis] <;> omega

theorem leaves_eq_countVec (w : Word) :
    (leaves w : ℤ) = 1 + (countVec (w.map Split.toOp)).d + 2 * (countVec (w.map Split.toOp)).t := by
  have := gain_eq_countVec w
  unfold leaves run; omega

/-- Edges of the leaf-count graph. -/
def Edge (a b : ℕ) : Prop := b = a + 1 ∨ b = a + 2

theorem edge_iff (a b : ℕ) : Edge a b ↔ ∃ s : Split, b = a + s.gain := by
  constructor
  · rintro (h | h)
    · exact ⟨.D, h⟩
    · exact ⟨.T, h⟩
  · rintro ⟨s, rfl⟩
    cases s
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Paths in the leaf-count graph. -/
inductive Path : ℕ → ℕ → Type
  | nil (a : ℕ) : Path a a
  | d {a b : ℕ} : Path (a + 1) b → Path a b
  | t {a b : ℕ} : Path (a + 2) b → Path a b

namespace Path

def length : {a b : ℕ} → Path a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .d p => p.length + 1
  | _, _, .t p => p.length + 1

def toWord : {a b : ℕ} → Path a b → Word
  | _, _, .nil _ => []
  | _, _, .d p => .D :: p.toWord
  | _, _, .t p => .T :: p.toWord

def append : {a b c : ℕ} → Path a b → Path b c → Path a c
  | _, _, _, .nil _, q => q
  | _, _, _, .d p, q => .d (p.append q)
  | _, _, _, .t p, q => .t (p.append q)

theorem length_append {a b c : ℕ} (p : Path a b) (q : Path b c) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append, length]
  | d p ih => simp only [append, length, ih]; omega
  | t p ih => simp only [append, length, ih]; omega

theorem run_toWord {a b : ℕ} (p : Path a b) : run a p.toWord = b := by
  induction p with
  | nil => rfl
  | d p ih => simp only [toWord, run, gain, Split.gain] at *; omega
  | t p ih => simp only [toWord, run, gain, Split.gain] at *; omega

theorem le {a b : ℕ} (p : Path a b) : a ≤ b := by
  have := p.run_toWord; unfold run at this; omega

def ofWord : (a b : ℕ) → (w : Word) → run a w = b → Path a b
  | a, b, [], h => (show a = b from h) ▸ Path.nil a
  | a, b, .D :: w, h => .d (ofWord (a + 1) b w (by simp only [run, gain, Split.gain] at *; omega))
  | a, b, .T :: w, h => .t (ofWord (a + 2) b w (by simp only [run, gain, Split.gain] at *; omega))

theorem toWord_ofWord (a b : ℕ) (w : Word) (h : run a w = b) : (ofWord a b w h).toWord = w := by
  induction w generalizing a with
  | nil =>
    have : a = b := h
    subst this; rfl
  | cons s w ih =>
    cases s
    · simp only [ofWord, toWord, ih]
    · simp only [ofWord, toWord, ih]

theorem toWord_injective {a b : ℕ} {p q : Path a b} (h : p.toWord = q.toWord) : p = q := by
  induction p with
  | nil a =>
    cases q with
    | nil => rfl
    | d q => simp [toWord] at h
    | t q => simp [toWord] at h
  | d p ih =>
    cases q with
    | nil => simp [toWord] at h
    | d q => simp only [toWord, List.cons.injEq, true_and] at h; rw [ih h]
    | t q => simp [toWord] at h
  | t p ih =>
    cases q with
    | nil => simp [toWord] at h
    | d q => simp [toWord] at h
    | t q => simp only [toWord, List.cons.injEq, true_and] at h; rw [ih h]

theorem ofWord_toWord {a b : ℕ} (p : Path a b) : ofWord a b p.toWord p.run_toWord = p :=
  toWord_injective (toWord_ofWord _ _ _ _)

theorem length_toWord {a b : ℕ} (p : Path a b) : p.toWord.length = p.length := by
  induction p with
  | nil => rfl
  | d p ih => simp [toWord, length, ih]
  | t p ih => simp [toWord, length, ih]

end Path

/-- Paths from a to b are in bijection with the words that lead from a to b. -/
def pathEquiv (a b : ℕ) : Path a b ≃ {w : Word // run a w = b} where
  toFun p := ⟨p.toWord, p.run_toWord⟩
  invFun w := Path.ofWord a b w.1 w.2
  left_inv p := p.ofWord_toWord
  right_inv _ := Subtype.ext (Path.toWord_ofWord _ _ _ _)

/-- All paths out of the seed are in bijection with all D/T words. -/
def seedEquiv : (Σ n, Path 1 n) ≃ Word where
  toFun p := p.2.toWord
  invFun w := ⟨leaves w, Path.ofWord 1 _ w rfl⟩
  left_inv := by
    rintro ⟨n, p⟩
    have key : ∀ (m : ℕ) (h : run 1 p.toWord = m),
        (⟨m, Path.ofWord 1 m p.toWord h⟩ : Σ n, Path 1 n) = ⟨n, p⟩ := by
      intro m h
      have : m = n := h.symm.trans p.run_toWord
      subst this
      rw [p.ofWord_toWord]
    exact key _ rfl
  right_inv w := Path.toWord_ofWord _ _ _ _

theorem path_word_bijection (n : ℕ) :
    Function.Bijective (pathEquiv 1 n) ∧
      ∀ p : Path 1 n, (pathEquiv 1 n p).1.length = p.length :=
  ⟨(pathEquiv 1 n).bijective, Path.length_toWord⟩

theorem all_words_bijection : Function.Bijective seedEquiv := seedEquiv.bijective

/-! ## (b) The shortest route -/

/-- ⌈m/2⌉ in ℕ. -/
def halfCeil (m : ℕ) : ℕ := m / 2 + m % 2

theorem halfCeil_eq_ceil (m : ℕ) : ⌈(m : ℝ) / 2⌉₊ = halfCeil m := by
  have h1 : m ≤ 2 * halfCeil m := by unfold halfCeil; omega
  have h2 : 2 * halfCeil m ≤ m + 1 := by unfold halfCeil; omega
  apply le_antisymm
  · rw [Nat.ceil_le]
    have : (m : ℝ) ≤ 2 * halfCeil m := by exact_mod_cast h1
    linarith
  · have h3 := Nat.le_ceil ((m : ℝ) / 2)
    have h4 : m ≤ 2 * ⌈(m : ℝ) / 2⌉₊ := by
      exact_mod_cast (show (m : ℝ) ≤ 2 * ⌈(m : ℝ) / 2⌉₊ by linarith)
    omega

/-- T^q D^r for an increase of m leaves. -/
def greedy (m : ℕ) : Word := List.replicate (m / 2) .T ++ List.replicate (m % 2) .D

/-- D^m. -/
def allD (m : ℕ) : Word := List.replicate m .D

theorem gain_append (u v : Word) : gain (u ++ v) = gain u + gain v := by
  induction u with
  | nil => simp [gain]
  | cons s u ih => simp only [List.cons_append, gain, ih]; omega

theorem gain_replicate (k : ℕ) (s : Split) : gain (List.replicate k s) = k * s.gain := by
  induction k with
  | zero => simp [gain]
  | succ k ih => simp only [List.replicate_succ, gain, ih, Nat.succ_mul]; omega

theorem gain_greedy (m : ℕ) : gain (greedy m) = m := by
  simp only [greedy, gain_append, gain_replicate, Split.gain]; omega

theorem length_greedy (m : ℕ) : (greedy m).length = halfCeil m := by
  simp [greedy, halfCeil]

theorem gain_allD (m : ℕ) : gain (allD m) = m := by
  simp [allD, gain_replicate, Split.gain]

theorem halfCeil_le_length (w : Word) : halfCeil (gain w) ≤ w.length := by
  have := gain_eq w; have := length_eq w; unfold halfCeil; omega

/-- The set of lengths of paths from a to b. -/
def pathLengths (a b : ℕ) : Set ℕ := {k | ∃ p : Path a b, p.length = k}

/-- Shortest-path distance in the leaf-count graph (meaningful for a ≤ b). -/
noncomputable def dist (a b : ℕ) : ℕ := sInf (pathLengths a b)

theorem isLeast_pathLengths {a b : ℕ} (h : a ≤ b) : IsLeast (pathLengths a b) (halfCeil (b - a)) := by
  constructor
  · have hw : run a (greedy (b - a)) = b := by unfold run; rw [gain_greedy]; omega
    refine ⟨Path.ofWord a b _ hw, ?_⟩
    rw [← Path.length_toWord, Path.toWord_ofWord, length_greedy]
  · rintro k ⟨p, rfl⟩
    have h1 := p.run_toWord
    have h2 := halfCeil_le_length p.toWord
    rw [p.length_toWord] at h2
    unfold run at h1
    rwa [show b - a = gain p.toWord by omega]

theorem dist_eq {a b : ℕ} (h : a ≤ b) : dist a b = halfCeil (b - a) :=
  (isLeast_pathLengths h).csInf_eq

theorem dist_attained {a b : ℕ} (h : a ≤ b) : ∃ p : Path a b, p.length = dist a b :=
  Nat.sInf_mem (isLeast_pathLengths h).nonempty

theorem dist_le_length {a b : ℕ} (p : Path a b) : dist a b ≤ p.length :=
  Nat.sInf_le ⟨p, rfl⟩

/-- Theorem 1: T^q D^r reaches n. -/
theorem greedy_reaches {n : ℕ} (hn : 1 ≤ n) : leaves (greedy (n - 1)) = n := by
  unfold leaves run; rw [gain_greedy]; omega

/-- Theorem 1: T^q D^r has length ⌈(n−1)/2⌉. -/
theorem greedy_length (n : ℕ) : (greedy (n - 1)).length = (n - 1) / 2 + (n - 1) % 2 :=
  length_greedy _

/-- Theorem 1: lower bound for every word. -/
theorem lower_bound {n : ℕ} (w : Word) (hw : leaves w = n) :
    (n - 1) / 2 + (n - 1) % 2 ≤ w.length := by
  have := halfCeil_le_length w
  unfold leaves run at hw; unfold halfCeil at this
  rw [show n - 1 = gain w by omega]; exact this

/-- The minimum word length is ⌈(n−1)/2⌉. -/
theorem min_word_length {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {k | ∃ w : Word, leaves w = n ∧ w.length = k} ((n - 1) / 2 + (n - 1) % 2) := by
  refine ⟨⟨_, greedy_reaches hn, greedy_length n⟩, ?_⟩
  rintro k ⟨w, hw, rfl⟩
  exact lower_bound w hw

/-- The shortest route from the seed equals the shortest word length. -/
theorem dist_seed {n : ℕ} (hn : 1 ≤ n) :
    dist 1 n = ⌈((n - 1 : ℕ) : ℝ) / 2⌉₊ ∧ dist 1 n = (n - 1) / 2 + (n - 1) % 2 := by
  rw [halfCeil_eq_ceil, dist_eq hn]; exact ⟨rfl, rfl⟩

/-- D alone reaches every count. -/
theorem allD_reaches {n : ℕ} (hn : 1 ≤ n) :
    leaves (allD (n - 1)) = n ∧ ∀ s ∈ allD (n - 1), s = .D := by
  refine ⟨?_, fun s hs => List.eq_of_mem_replicate hs⟩
  unfold leaves run; rw [gain_allD]; omega

/-- The paper's example: 4 is reached by T D. -/
theorem example_four : greedy (4 - 1) = [.T, .D] ∧ leaves [.T, .D] = 4 := ⟨rfl, rfl⟩

/-! ## (c) Metric properties -/

theorem dist_self (a : ℕ) : dist a a = 0 :=
  Nat.le_zero.mp (dist_le_length (Path.nil a))

theorem dist_eq_zero_iff {a b : ℕ} (h : a ≤ b) : dist a b = 0 ↔ a = b := by
  rw [dist_eq h]; unfold halfCeil; omega

/-- Triangle inequality, proved by concatenating shortest paths. -/
theorem dist_triangle {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    dist a c ≤ dist a b + dist b c := by
  obtain ⟨p, hp⟩ := dist_attained hab
  obtain ⟨q, hq⟩ := dist_attained hbc
  rw [← hp, ← hq, ← Path.length_append]
  exact dist_le_length _

/-- No path goes backwards, so dist is a directed distance. -/
theorem no_backward_path {a b : ℕ} (h : b < a) : IsEmpty (Path a b) :=
  ⟨fun p => absurd p.le (by omega)⟩

/-- Symmetrized distance (an extension; the graph itself is one-way). -/
noncomputable def symDist (a b : ℕ) : ℕ := dist (min a b) (max a b)

theorem symDist_eq (a b : ℕ) : symDist a b = halfCeil (max a b - min a b) :=
  dist_eq (min_le_max)

theorem symDist_metric :
    (∀ a b, symDist a b = 0 ↔ a = b) ∧ (∀ a b, symDist a b = symDist b a) ∧
      (∀ a b c, symDist a c ≤ symDist a b + symDist b c) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩ <;>
    simp only [symDist_eq, halfCeil] <;> omega

/-! ## (d) Weighted costs -/

def Split.cost (cD cT : ℝ) : Split → ℝ
  | .D => cD
  | .T => cT

def cost (cD cT : ℝ) : Word → ℝ
  | [] => 0
  | s :: w => s.cost cD cT + cost cD cT w

def Path.weight (cD cT : ℝ) : {a b : ℕ} → Path a b → ℝ
  | _, _, .nil _ => 0
  | _, _, .d p => cD + p.weight cD cT
  | _, _, .t p => cT + p.weight cD cT

theorem Path.weight_toWord (cD cT : ℝ) {a b : ℕ} (p : Path a b) :
    cost cD cT p.toWord = p.weight cD cT := by
  induction p with
  | nil => rfl
  | d p ih => simp [Path.toWord, Path.weight, ShortestRouteBridge.cost, Split.cost, ih]
  | t p ih => simp [Path.toWord, Path.weight, ShortestRouteBridge.cost, Split.cost, ih]

theorem cost_eq (cD cT : ℝ) (w : Word) : cost cD cT w = nD w * cD + nT w * cT := by
  induction w with
  | nil => simp [cost, nD, nT]
  | cons s w ih => cases s <;> simp only [cost, Split.cost, nD, nT, ih] <;> push_cast <;> ring

theorem cost_append (cD cT : ℝ) (u v : Word) : cost cD cT (u ++ v) = cost cD cT u + cost cD cT v := by
  induction u with
  | nil => simp [cost]
  | cons s u ih => simp only [List.cons_append, cost, ih]; ring

theorem cost_replicate (cD cT : ℝ) (k : ℕ) (s : Split) :
    cost cD cT (List.replicate k s) = k * s.cost cD cT := by
  induction k with
  | zero => simp [cost]
  | succ k ih => simp only [List.replicate_succ, cost, ih]; push_cast; ring

theorem cost_greedy (cD cT : ℝ) (m : ℕ) :
    cost cD cT (greedy m) = (m / 2 : ℕ) * cT + (m % 2 : ℕ) * cD := by
  simp [greedy, cost_append, cost_replicate, Split.cost]

theorem cost_allD (cD cT : ℝ) (m : ℕ) : cost cD cT (allD m) = m * cD := by
  simp [allD, cost_replicate, Split.cost]

/-- Exchange identity: each T replaced by two D's changes the cost by 2cD − cT. -/
theorem cost_sub_greedy (cD cT : ℝ) (w : Word) :
    cost cD cT w - cost cD cT (greedy (gain w)) =
      (((gain w / 2 : ℕ) : ℝ) - nT w) * (2 * cD - cT) := by
  have hg := gain_eq w
  have hn : nD w + 2 * nT w = 2 * (gain w / 2) + gain w % 2 := by omega
  have hr : (nD w : ℝ) + 2 * nT w = 2 * ((gain w / 2 : ℕ) : ℝ) + ((gain w % 2 : ℕ) : ℝ) := by
    exact_mod_cast hn
  rw [cost_greedy, cost_eq]
  have := congrArg (cD * ·) hr
  linarith

theorem cost_sub_allD (cD cT : ℝ) (w : Word) :
    cost cD cT w - cost cD cT (allD (gain w)) = (nT w : ℝ) * (cT - 2 * cD) := by
  rw [cost_allD, cost_eq, gain_eq]; push_cast; ring

theorem nT_le (w : Word) : (nT w : ℝ) ≤ ((gain w / 2 : ℕ) : ℝ) := by
  have := gain_eq w
  exact_mod_cast (show nT w ≤ gain w / 2 by omega)

/-- Costs of all paths from a to b. -/
def pathCosts (cD cT : ℝ) (a b : ℕ) : Set ℝ := {c | ∃ p : Path a b, p.weight cD cT = c}

theorem isLeast_pathCosts (cD cT : ℝ) {a b : ℕ} (h : a ≤ b) (g : Word) (hg : gain g = b - a)
    (hopt : ∀ w : Word, gain w = b - a → cost cD cT g ≤ cost cD cT w) :
    IsLeast (pathCosts cD cT a b) (cost cD cT g) := by
  constructor
  · have hw : run a g = b := by unfold run; omega
    exact ⟨Path.ofWord a b g hw, by rw [← Path.weight_toWord, Path.toWord_ofWord]⟩
  · rintro c ⟨p, rfl⟩
    have h1 := p.run_toWord
    unfold run at h1
    rw [← Path.weight_toWord]
    exact hopt _ (by omega)

theorem greedy_le_of_le {cD cT : ℝ} (hc : cT ≤ 2 * cD) (w : Word) :
    cost cD cT (greedy (gain w)) ≤ cost cD cT w := by
  have := cost_sub_greedy cD cT w
  have := mul_nonneg (sub_nonneg.mpr (nT_le w)) (sub_nonneg.mpr hc)
  linarith

theorem allD_le_of_le {cD cT : ℝ} (hc : 2 * cD ≤ cT) (w : Word) :
    cost cD cT (allD (gain w)) ≤ cost cD cT w := by
  have := cost_sub_allD cD cT w
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (nT w)) (sub_nonneg.mpr hc)
  linarith

/-- If cT ≤ 2cD, greedy T^q D^r is a cheapest route. -/
theorem greedy_optimal {cD cT : ℝ} (_hD : 0 < cD) (_hT : 0 < cT) (hc : cT ≤ 2 * cD)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (pathCosts cD cT 1 n) (cost cD cT (greedy (n - 1))) :=
  isLeast_pathCosts cD cT hn _ (gain_greedy _) fun w hw => hw ▸ greedy_le_of_le hc w

/-- If 2cD < cT, D^(n−1) is a cheapest route. -/
theorem allD_optimal {cD cT : ℝ} (_hD : 0 < cD) (_hT : 0 < cT) (hc : 2 * cD < cT)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (pathCosts cD cT 1 n) (cost cD cT (allD (n - 1))) :=
  isLeast_pathCosts cD cT hn _ (gain_allD _) fun w hw => hw ▸ allD_le_of_le hc.le w

/-- If 2cD < cT, D^(n−1) is the unique cheapest word. -/
theorem allD_unique {cD cT : ℝ} (hc : 2 * cD < cT) (w : Word)
    (hw : cost cD cT w ≤ cost cD cT (allD (gain w))) : w = allD (gain w) := by
  have h := cost_sub_allD cD cT w
  have h0 : nT w = 0 := by
    by_contra hne
    have : (0 : ℝ) < nT w := by exact_mod_cast Nat.pos_of_ne_zero hne
    have := mul_pos this (sub_pos.mpr hc)
    linarith
  unfold allD
  rw [List.eq_replicate_iff]
  have hg := gain_eq w; have hl := length_eq w
  refine ⟨by omega, ?_⟩
  clear h hw hg hl
  induction w with
  | nil => simp
  | cons s w ih =>
    cases s
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact ih h0 x hx
    · simp [nT] at h0

/-- Converse: once a T fits (n ≥ 3), greedy is optimal exactly when cT ≤ 2cD. -/
theorem greedy_optimal_iff {cD cT : ℝ} (_hD : 0 < cD) (_hT : 0 < cT) {n : ℕ} (hn : 3 ≤ n) :
    IsLeast (pathCosts cD cT 1 n) (cost cD cT (greedy (n - 1))) ↔ cT ≤ 2 * cD := by
  refine ⟨fun h => ?_, fun hc => greedy_optimal _hD _hT hc (by omega)⟩
  by_contra hc
  have hc' : 2 * cD < cT := lt_of_not_ge hc
  have h1 := h.2 (allD_optimal _hD _hT hc' (by omega)).1
  rw [cost_greedy, cost_allD] at h1
  have hn' : 2 * ((n - 1) / 2) + (n - 1) % 2 = n - 1 := by omega
  have hr : 2 * (((n - 1) / 2 : ℕ) : ℝ) + (((n - 1) % 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hn'
  have hq : (0 : ℝ) < (((n - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (n - 1) / 2 by omega)
  have := mul_pos hq (sub_pos.mpr hc')
  rw [← hr] at h1
  linarith

/-- Greedy is optimal for every target iff cT ≤ 2cD. -/
theorem greedy_always_optimal_iff {cD cT : ℝ} (hD : 0 < cD) (hT : 0 < cT) :
    (∀ n, 1 ≤ n → IsLeast (pathCosts cD cT 1 n) (cost cD cT (greedy (n - 1)))) ↔ cT ≤ 2 * cD :=
  ⟨fun h => (greedy_optimal_iff hD hT (le_refl 3)).mp (h 3 (by omega)),
    fun hc _ hn => greedy_optimal hD hT hc hn⟩

/-- At cT = 2cD every word reaching n costs the same. -/
theorem cost_tie {cD cT : ℝ} (hc : cT = 2 * cD) (w : Word) : cost cD cT w = gain w * cD := by
  have := cost_sub_allD cD cT w
  rw [cost_allD] at this
  subst hc; linarith

/-- The cheapest-route recipe for any costs. -/
noncomputable def bestWord (cD cT : ℝ) (m : ℕ) : Word := if cT ≤ 2 * cD then greedy m else allD m

/-- Closed form of the cheapest cost for an increase of m leaves. -/
noncomputable def bestCost (cD cT : ℝ) (m : ℕ) : ℝ :=
  (m / 2 : ℕ) * min cT (2 * cD) + (m % 2 : ℕ) * cD

theorem cost_bestWord (cD cT : ℝ) (m : ℕ) : cost cD cT (bestWord cD cT m) = bestCost cD cT m := by
  unfold bestWord bestCost
  split_ifs with hc
  · rw [cost_greedy, min_eq_left hc]
  · rw [cost_allD, min_eq_right (le_of_not_ge hc)]
    have hn' : 2 * (m / 2) + m % 2 = m := by omega
    have hr : 2 * ((m / 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hn'
    rw [← hr]; ring

/-- General statement: the cheapest route cost between any a ≤ b. -/
theorem weighted_closed_form {cD cT : ℝ} (_hD : 0 < cD) (_hT : 0 < cT) {a b : ℕ} (h : a ≤ b) :
    IsLeast (pathCosts cD cT a b) (bestCost cD cT (b - a)) := by
  rw [← cost_bestWord]
  apply isLeast_pathCosts cD cT h
  · unfold bestWord; split_ifs
    · exact gain_greedy _
    · exact gain_allD _
  · intro w hw
    rw [← hw]
    unfold bestWord; split_ifs with hc
    · exact greedy_le_of_le hc w
    · exact allD_le_of_le (le_of_not_ge hc) w

theorem weighted_triangle {cD cT : ℝ} (hD : 0 < cD) (hT : 0 < cT) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    bestCost cD cT (c - a) ≤ bestCost cD cT (b - a) + bestCost cD cT (c - b) := by
  have cat : ∀ {x y z : ℕ} (p : Path x y) (q : Path y z),
      (p.append q).weight cD cT = p.weight cD cT + q.weight cD cT := by
    intro x y z p q
    induction p with
    | nil => simp [Path.append, Path.weight]
    | d p ih => simp only [Path.append, Path.weight, ih]; ring
    | t p ih => simp only [Path.append, Path.weight, ih]; ring
  obtain ⟨p, hp⟩ := (weighted_closed_form hD hT hab).1
  obtain ⟨q, hq⟩ := (weighted_closed_form hD hT hbc).1
  exact (weighted_closed_form hD hT (hab.trans hbc)).2 ⟨p.append q, by rw [cat, hp, hq]⟩

/-! ## (e) Order independence -/

theorem gain_perm {u v : Word} (h : u.Perm v) : gain u = gain v := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [gain, ih]
  | swap s t _ => simp only [gain]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem run_perm (a : ℕ) {u v : Word} (h : u.Perm v) : run a u = run a v := by
  unfold run; rw [gain_perm h]

theorem cost_perm (cD cT : ℝ) {u v : Word} (h : u.Perm v) : cost cD cT u = cost cD cT v := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [cost, ih]
  | swap _ _ _ => simp only [cost]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem run_append_comm (a : ℕ) (u v : Word) : run a (u ++ v) = run a (v ++ u) :=
  run_perm a List.perm_append_comm

/-- Any rearrangement of a word reaches the same count, with the same length and cost. -/
theorem order_independent (cD cT : ℝ) {u v : Word} (h : u.Perm v) :
    leaves u = leaves v ∧ u.length = v.length ∧ cost cD cT u = cost cD cT v :=
  ⟨run_perm 1 h, h.length_eq, cost_perm cD cT h⟩

/-- Every word is a rearrangement of T^t D^d, so only the counts matter. -/
theorem perm_canonical (w : Word) :
    w.Perm (List.replicate (nT w) .T ++ List.replicate (nD w) .D) := by
  induction w with
  | nil => exact List.Perm.nil
  | cons s w ih =>
    cases s
    · simp only [nT, nD, List.replicate_succ]
      exact (ih.cons _).trans List.perm_middle.symm
    · simp only [nT, nD, List.replicate_succ, List.cons_append]
      exact ih.cons _

end ShortestRouteBridge

#print axioms ShortestRouteBridge.Split.ofOp?_toOp
#print axioms ShortestRouteBridge.Split.toOp_of_ofOp?
#print axioms ShortestRouteBridge.gain_eq
#print axioms ShortestRouteBridge.length_eq
#print axioms ShortestRouteBridge.leaves_eq
#print axioms ShortestRouteBridge.gain_eq_countVec
#print axioms ShortestRouteBridge.leaves_eq_countVec
#print axioms ShortestRouteBridge.edge_iff
#print axioms ShortestRouteBridge.Path.length_append
#print axioms ShortestRouteBridge.Path.run_toWord
#print axioms ShortestRouteBridge.Path.le
#print axioms ShortestRouteBridge.Path.toWord_ofWord
#print axioms ShortestRouteBridge.Path.toWord_injective
#print axioms ShortestRouteBridge.Path.ofWord_toWord
#print axioms ShortestRouteBridge.Path.length_toWord
#print axioms ShortestRouteBridge.path_word_bijection
#print axioms ShortestRouteBridge.all_words_bijection
#print axioms ShortestRouteBridge.halfCeil_eq_ceil
#print axioms ShortestRouteBridge.gain_append
#print axioms ShortestRouteBridge.gain_replicate
#print axioms ShortestRouteBridge.gain_greedy
#print axioms ShortestRouteBridge.length_greedy
#print axioms ShortestRouteBridge.gain_allD
#print axioms ShortestRouteBridge.halfCeil_le_length
#print axioms ShortestRouteBridge.isLeast_pathLengths
#print axioms ShortestRouteBridge.dist_eq
#print axioms ShortestRouteBridge.dist_attained
#print axioms ShortestRouteBridge.dist_le_length
#print axioms ShortestRouteBridge.greedy_reaches
#print axioms ShortestRouteBridge.greedy_length
#print axioms ShortestRouteBridge.lower_bound
#print axioms ShortestRouteBridge.min_word_length
#print axioms ShortestRouteBridge.dist_seed
#print axioms ShortestRouteBridge.allD_reaches
#print axioms ShortestRouteBridge.example_four
#print axioms ShortestRouteBridge.dist_self
#print axioms ShortestRouteBridge.dist_eq_zero_iff
#print axioms ShortestRouteBridge.dist_triangle
#print axioms ShortestRouteBridge.no_backward_path
#print axioms ShortestRouteBridge.symDist_eq
#print axioms ShortestRouteBridge.symDist_metric
#print axioms ShortestRouteBridge.Path.weight_toWord
#print axioms ShortestRouteBridge.cost_eq
#print axioms ShortestRouteBridge.cost_append
#print axioms ShortestRouteBridge.cost_replicate
#print axioms ShortestRouteBridge.cost_greedy
#print axioms ShortestRouteBridge.cost_allD
#print axioms ShortestRouteBridge.cost_sub_greedy
#print axioms ShortestRouteBridge.cost_sub_allD
#print axioms ShortestRouteBridge.nT_le
#print axioms ShortestRouteBridge.isLeast_pathCosts
#print axioms ShortestRouteBridge.greedy_le_of_le
#print axioms ShortestRouteBridge.allD_le_of_le
#print axioms ShortestRouteBridge.greedy_optimal
#print axioms ShortestRouteBridge.allD_optimal
#print axioms ShortestRouteBridge.allD_unique
#print axioms ShortestRouteBridge.greedy_optimal_iff
#print axioms ShortestRouteBridge.greedy_always_optimal_iff
#print axioms ShortestRouteBridge.cost_tie
#print axioms ShortestRouteBridge.cost_bestWord
#print axioms ShortestRouteBridge.weighted_closed_form
#print axioms ShortestRouteBridge.weighted_triangle
#print axioms ShortestRouteBridge.gain_perm
#print axioms ShortestRouteBridge.run_perm
#print axioms ShortestRouteBridge.cost_perm
#print axioms ShortestRouteBridge.run_append_comm
#print axioms ShortestRouteBridge.order_independent
#print axioms ShortestRouteBridge.perm_canonical
