import ShortestRoute
import Mathlib.Data.Nat.Log

/-!
# Bridge 3: shortest routes with blockers, tolls and non-commuting moves

Extends ShortestRoute.lean (imported). Lean 4.34.1, Mathlib d13f23b.

1. Blocked counts on the D/T leaf-count graph: reachability, the adaptive
   router, and an exact formula for the extra steps.
2. Per-node costs (tolls): a dynamic program equal to the minimum path cost.
3. Arbitrary finite sets of forward moves, including X : n → 2n.

Blockers, tolls and X are extensions for routing; they are not in the paper.
As before only the leaf count is tracked.
-/

set_option linter.deprecated false

namespace ShortestRouteBlockers

open ShortestRouteBridge

/-! ## 1. Blocked stops -/

/-- A decidable set of blocked counts: B k = true means k is blocked. -/
abbrev Blocks := ℕ → Bool

/-- Every count that w lands on, starting from a, is open. -/
def Clear (B : Blocks) : ℕ → Word → Prop
  | _, [] => True
  | a, s :: w => B (a + s.gain) = false ∧ Clear B (a + s.gain) w

/-- A route in the blocked graph from a to b. -/
def Route (B : Blocks) (a b : ℕ) (w : Word) : Prop := Clear B a w ∧ run a w = b

def Reachable (B : Blocks) (n : ℕ) : Prop := ∃ w, Route B 1 n w

/-- Lengths of all routes from a to b in the blocked graph. -/
def blockedLengths (B : Blocks) (a b : ℕ) : Set ℕ := {l | ∃ w, Route B a b w ∧ w.length = l}

/-- Shortest distance in the blocked graph (meaningful when a route exists). -/
noncomputable def bdist (B : Blocks) (a b : ℕ) : ℕ := sInf (blockedLengths B a b)

/-- The same set, phrased with the Path type of ShortestRoute. -/
theorem blockedLengths_eq_paths (B : Blocks) (a b : ℕ) :
    blockedLengths B a b = {l | ∃ p : Path a b, Clear B a p.toWord ∧ p.length = l} := by
  ext l
  constructor
  · rintro ⟨w, ⟨hc, hr⟩, rfl⟩
    refine ⟨Path.ofWord a b w hr, ?_, ?_⟩
    · rwa [Path.toWord_ofWord]
    · rw [← Path.length_toWord, Path.toWord_ofWord]
  · rintro ⟨p, hc, rfl⟩
    exact ⟨p.toWord, ⟨hc, p.run_toWord⟩, p.length_toWord⟩

/-- No two consecutive blocked counts strictly between a and b. -/
def NoWall (B : Blocks) (a b : ℕ) : Prop :=
  ∀ k, a < k → k + 1 < b → ¬ (B k = true ∧ B (k + 1) = true)

theorem clear_noWall {B : Blocks} {a : ℕ} {w : Word} (h : Clear B a w) :
    NoWall B a (run a w) := by
  induction w generalizing a with
  | nil => intro k h1 h2; simp only [run, gain] at h2; omega
  | cons s w ih =>
    obtain ⟨hs, hw⟩ := h
    intro k h1 h2 ⟨hk, hk1⟩
    have hr : run (a + s.gain) w = run a (s :: w) := by simp only [run, gain]; omega
    rw [← hr] at h2
    have hle : a + s.gain ≤ run (a + s.gain) w := by simp only [run]; omega
    by_cases hlt : a + s.gain < k
    · exact ih hw k hlt h2 ⟨hk, hk1⟩
    · have hg : s.gain = 1 ∨ s.gain = 2 := by cases s <;> simp [Split.gain]
      have : k = a + s.gain ∨ k + 1 = a + s.gain := by omega
      rcases this with e | e
      · rw [e, hs] at hk; exact absurd hk (by simp)
      · rw [e, hs] at hk1; exact absurd hk1 (by simp)

theorem run_cons (a : ℕ) (s : Split) (w : Word) : run a (s :: w) = run (a + s.gain) w := by
  simp only [run, gain]; omega

/-- The adaptive router with d leaves still to go before n:
take T if it fits and lands on an open count, else D if that is open, else fail. -/
def routeAux (B : Blocks) (n : ℕ) : ℕ → Option Word
  | 0 => some []
  | 1 => if B n then none else some [.D]
  | d + 2 =>
    if B (n - d) = false then (routeAux B n d).map (.T :: ·)
    else if B (n - (d + 1)) = false then (routeAux B n (d + 1)).map (.D :: ·)
    else none

/-- The adaptive router from k to n. -/
def route (B : Blocks) (k n : ℕ) : Option Word :=
  if k ≤ n then routeAux B n (n - k) else none

theorem route_self (B : Blocks) (n : ℕ) : route B n n = some [] := by
  simp [route, routeAux]

/-- The router is exactly the stated rule. -/
theorem route_step (B : Blocks) {k n : ℕ} (h : k < n) :
    route B k n =
      if k + 2 ≤ n ∧ B (k + 2) = false then (route B (k + 2) n).map (.T :: ·)
      else if B (k + 1) = false then (route B (k + 1) n).map (.D :: ·)
      else none := by
  obtain ⟨d, hd⟩ : ∃ d, n = k + d + 1 := ⟨n - k - 1, by omega⟩
  subst hd
  cases d with
  | zero =>
    have e1 : k + 0 + 1 - k = 1 := by omega
    simp only [route, e1, Nat.sub_self, show k ≤ k + 0 + 1 by omega, le_refl, if_true,
      show ¬ (k + 2 ≤ k + 0 + 1) by omega, false_and, if_false, routeAux, Nat.add_zero]
    cases B (k + 1) <;> rfl
  | succ d =>
    have e1 : k + (d + 1) + 1 - k = d + 2 := by omega
    have e2 : k + (d + 1) + 1 - (k + 2) = d := by omega
    have e3 : k + (d + 1) + 1 - (k + 1) = d + 1 := by omega
    have e4 : k + (d + 1) + 1 - d = k + 2 := by omega
    have e5 : k + (d + 1) + 1 - (d + 1) = k + 1 := by omega
    simp only [route, e1, e2, e3, show k ≤ k + (d + 1) + 1 by omega,
      show k + 2 ≤ k + (d + 1) + 1 by omega, show k + 1 ≤ k + (d + 1) + 1 by omega,
      if_true, true_and]
    rw [routeAux, e4, e5]

theorem route_T (B : Blocks) {k n : ℕ} (h : k + 2 ≤ n) (hT : B (k + 2) = false) :
    route B k n = (route B (k + 2) n).map (.T :: ·) := by
  rw [route_step B (show k < n by omega), if_pos ⟨h, hT⟩]

theorem route_D (B : Blocks) {k n : ℕ} (h : k < n) (hT : ¬ (k + 2 ≤ n ∧ B (k + 2) = false))
    (hD : B (k + 1) = false) :
    route B k n = (route B (k + 1) n).map (.D :: ·) := by
  rw [route_step B h, if_neg hT, if_pos hD]

/-- Whatever the router returns is a valid route. -/
theorem route_sound (B : Blocks) (n : ℕ) :
    ∀ d k r, n - k = d → k ≤ n → route B k n = some r → Route B k n r := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k r hd hk hr
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [route_self] at hr; cases hr; exact ⟨trivial, rfl⟩
    rw [route_step B hlt] at hr
    split_ifs at hr with hT hD
    · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨c, e⟩ := ih (n - (k + 2)) (by omega) (k + 2) r' rfl hT.1 h'
      exact ⟨⟨hT.2, c⟩, by rw [run_cons]; exact e⟩
    · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨c, e⟩ := ih (n - (k + 1)) (by omega) (k + 1) r' rfl hlt h'
      exact ⟨⟨hD, c⟩, by rw [run_cons]; exact e⟩

/-- With no wall ahead and an open target, the router succeeds. -/
theorem route_complete (B : Blocks) (n : ℕ) (hn : B n = false) :
    ∀ d k, n - k = d → k ≤ n → NoWall B k n → ∃ r, route B k n = some r := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd hk hw
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨[], route_self B k⟩
    by_cases hT : k + 2 ≤ n ∧ B (k + 2) = false
    · obtain ⟨r, hr⟩ := ih (n - (k + 2)) (by omega) (k + 2) rfl hT.1
        (fun j h1 h2 => hw j (by omega) h2)
      exact ⟨.T :: r, by rw [route_T B hT.1 hT.2, hr]; rfl⟩
    · have hD : B (k + 1) = false := by
        cases hb : B (k + 1)
        · rfl
        · exfalso
          rcases Nat.eq_or_lt_of_le (show k + 1 ≤ n from hlt) with rfl | h2
          · rw [hb] at hn; exact absurd hn (by simp)
          · have hb2 : B (k + 2) = true := by
              cases h3 : B (k + 2)
              · exact absurd ⟨h2, h3⟩ hT
              · rfl
            rcases Nat.eq_or_lt_of_le (show k + 2 ≤ n from h2) with rfl | h3
            · rw [hb2] at hn; exact absurd hn (by simp)
            · exact hw (k + 1) (by omega) h3 ⟨hb, hb2⟩
      obtain ⟨r, hr⟩ := ih (n - (k + 1)) (by omega) (k + 1) rfl hlt
        (fun j h1 h2 => hw j (by omega) h2)
      exact ⟨.D :: r, by rw [route_D B hlt hT hD, hr]; rfl⟩

theorem clear_last {B : Blocks} {a : ℕ} {w : Word} (ha : B a = false) (h : Clear B a w) :
    B (run a w) = false := by
  induction w generalizing a with
  | nil => exact ha
  | cons s w ih => rw [run_cons]; exact ih h.1 h.2

theorem route_of_exists {B : Blocks} {k n : ℕ} {w : Word} (hk : B k = false)
    (h : Route B k n w) : ∃ r, route B k n = some r := by
  obtain ⟨hc, rfl⟩ := h
  exact route_complete B _ (clear_last hk hc) _ k rfl (by simp only [run]; omega) (clear_noWall hc)

/-- 1a. Reachability criterion. -/
theorem reachable_iff (B : Blocks) {n : ℕ} (hn : 1 ≤ n) (_h1 : B 1 = false) (hB : B n = false) :
    Reachable B n ↔ ∀ k, 1 < k → k + 1 < n → ¬ (B k = true ∧ B (k + 1) = true) := by
  constructor
  · rintro ⟨w, hc, rfl⟩; exact clear_noWall hc
  · intro hw
    obtain ⟨r, hr⟩ := route_complete B n hB _ 1 rfl hn hw
    exact ⟨r, route_sound B n _ 1 r rfl hn hr⟩

/-- Unconditional form, covering blocked targets too. -/
theorem reachable_iff' (B : Blocks) {n : ℕ} (hn : 1 ≤ n) (h1 : B 1 = false) :
    Reachable B n ↔ B n = false ∧ NoWall B 1 n := by
  constructor
  · rintro ⟨w, hc, rfl⟩; exact ⟨clear_last h1 hc, clear_noWall hc⟩
  · rintro ⟨hB, hw⟩; exact (reachable_iff B hn h1 hB).mpr hw

theorem route_isSome_iff (B : Blocks) {n : ℕ} (hn : 1 ≤ n) (h1 : B 1 = false) :
    (route B 1 n).isSome ↔ Reachable B n := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨r, route_sound B n _ 1 r rfl hn hr⟩
  · rintro ⟨w, hw⟩
    obtain ⟨r, hr⟩ := route_of_exists h1 hw
    simp [hr]

/-- Joint induction: the router is optimal from k, and starting one count
further ahead never needs more steps. -/
theorem route_inv (B : Blocks) (n : ℕ) :
    ∀ d k, n - k = d → k ≤ n → B k = false →
      (∀ w r, Route B k n w → route B k n = some r → r.length ≤ w.length) ∧
      (k + 1 ≤ n → B (k + 1) = false → ∀ r s, route B k n = some r →
        route B (k + 1) n = some s → s.length ≤ r.length) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd hk hko
    have ahead : ∀ j, k < j → j ≤ n → B j = false →
        (∀ w r, Route B j n w → route B j n = some r → r.length ≤ w.length) ∧
        (j + 1 ≤ n → B (j + 1) = false → ∀ r s, route B j n = some r →
          route B (j + 1) n = some s → s.length ≤ r.length) :=
      fun j h1 h2 h3 => ih (n - j) (by omega) j rfl h2 h3
    by_cases hT : k + 2 ≤ n ∧ B (k + 2) = false
    · have hrk := route_T B hT.1 hT.2
      obtain ⟨opt2, mono2⟩ := ahead (k + 2) (by omega) hT.1 hT.2
      constructor
      · intro w r hw hr
        rw [hrk] at hr
        obtain ⟨r2, hr2, rfl⟩ := Option.map_eq_some_iff.mp hr
        obtain ⟨hc, he⟩ := hw
        cases w with
        | nil => simp only [run, gain] at he; omega
        | cons s w =>
          rw [run_cons] at he
          cases s
          · -- the other route opens with D
            have hD : B (k + 1) = false := hc.1
            have hw1 : Route B (k + 1) n w := ⟨hc.2, he⟩
            obtain ⟨opt1, mono1⟩ := ahead (k + 1) (by omega) (by omega) hD
            obtain ⟨r1, hr1⟩ := route_of_exists hD hw1
            have := opt1 w r1 hw1 hr1
            have := mono1 hT.1 hT.2 r1 r2 hr1 hr2
            simp only [List.length_cons]; omega
          · have := opt2 w r2 ⟨hc.2, he⟩ hr2
            simp only [List.length_cons]; omega
      · intro _ hD r s hr hs
        rw [hrk] at hr
        obtain ⟨r2, hr2, rfl⟩ := Option.map_eq_some_iff.mp hr
        by_cases hT1 : k + 1 + 2 ≤ n ∧ B (k + 1 + 2) = false
        · rw [route_T B hT1.1 hT1.2] at hs
          obtain ⟨s3, hs3, rfl⟩ := Option.map_eq_some_iff.mp hs
          have := mono2 hT1.1 hT1.2 r2 s3 hr2 hs3
          simp only [List.length_cons]; omega
        · rw [route_D B (by omega) hT1 hT.2] at hs
          have hs' : (route B (k + 2) n).map (.D :: ·) = some s := hs
          rw [hr2] at hs'; cases hs'; exact le_refl _
    · have hD : k < n → ∀ r, route B k n = some r →
          B (k + 1) = false ∧ ∃ r1, route B (k + 1) n = some r1 ∧ r = .D :: r1 := by
        intro hlt r hr
        rw [route_step B hlt, if_neg hT] at hr
        split_ifs at hr with hDo
        obtain ⟨r1, hr1, rfl⟩ := Option.map_eq_some_iff.mp hr
        exact ⟨hDo, r1, hr1, rfl⟩
      constructor
      · intro w r hw hr
        obtain ⟨hc, he⟩ := hw
        cases w with
        | nil =>
          simp only [run, gain, Nat.add_zero] at he; subst he
          rw [route_self] at hr; cases hr; exact le_refl _
        | cons s w =>
          rw [run_cons] at he
          have hle : k + s.gain ≤ n := by rw [← he]; simp only [run]; omega
          cases s
          · obtain ⟨hDo, r1, hr1, rfl⟩ := hD hle r hr
            have := (ahead (k + 1) (by omega) hle hDo).1 w r1 ⟨hc.2, he⟩ hr1
            simp only [List.length_cons]; omega
          · exact absurd ⟨hle, hc.1⟩ hT
      · intro hlt _ r s hr hs
        obtain ⟨_, r1, hr1, rfl⟩ := hD hlt r hr
        rw [hr1] at hs; cases hs; simp

/-- 1b, general start. -/
theorem route_optimal_from (B : Blocks) {k n : ℕ} (hk : B k = false)
    (h : ∃ w, Route B k n w) :
    ∃ r, route B k n = some r ∧ Route B k n r ∧ IsLeast (blockedLengths B k n) r.length := by
  obtain ⟨w, hw⟩ := h
  have hle : k ≤ n := by rw [← hw.2]; simp only [run]; omega
  obtain ⟨r, hr⟩ := route_of_exists hk hw
  have hrr := route_sound B n _ k r rfl hle hr
  exact ⟨r, hr, hrr, ⟨r, hrr, rfl⟩, fun l ⟨w', hw', hl⟩ =>
    hl ▸ (route_inv B n _ k rfl hle hk).1 w' r hw' hr⟩

/-- 1b. Whenever n is reachable, the adaptive router reaches n by a shortest route. -/
theorem route_optimal (B : Blocks) {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    ∃ r, route B 1 n = some r ∧ Route B 1 n r ∧
      IsLeast (blockedLengths B 1 n) r.length ∧ r.length = bdist B 1 n := by
  obtain ⟨r, hr, hrr, hl⟩ := route_optimal_from B h1 h
  exact ⟨r, hr, hrr, hl, hl.csInf_eq.symm⟩

/-- The fixed word TD fails with 3 blocked, the router finds DT. -/
theorem example_blocked_three :
    let B : Blocks := fun k => k == 3
    ¬ Clear B 1 (greedy 3) ∧ route B 1 4 = some [.D, .T] := by
  intro B
  refine ⟨?_, rfl⟩
  simp [B, greedy, Clear, Split.gain]

/-- With blockers, validity depends on order even though the endpoint does not. -/
theorem validity_order_dependent :
    ∃ (B : Blocks) (u v : Word), u.Perm v ∧ run 1 u = run 1 v ∧ Clear B 1 u ∧ ¬ Clear B 1 v :=
  ⟨fun k => k == 3, [.D, .T], [.T, .D], List.Perm.swap _ _ _, rfl,
    by simp [Clear, Split.gain], by simp [Clear, Split.gain]⟩

/-! ### 1c. Lower bound and exact extra cost -/

theorem blocked_lower_bound {B : Blocks} {n : ℕ} {w : Word} (h : Route B 1 n w) :
    ⌈((n - 1 : ℕ) : ℝ) / 2⌉₊ ≤ w.length := by
  rw [halfCeil_eq_ceil]; exact lower_bound w h.2

theorem bdist_lower_bound {B : Blocks} {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    ⌈((n - 1 : ℕ) : ℝ) / 2⌉₊ ≤ bdist B 1 n ∧ dist 1 n ≤ bdist B 1 n := by
  obtain ⟨r, _, hr, _, he⟩ := route_optimal B h1 h
  rw [← he]
  refine ⟨blocked_lower_bound hr, ?_⟩
  have := dist_le_length (Path.ofWord 1 n r hr.2)
  rwa [← Path.length_toWord, Path.toWord_ofWord] at this

/-- Free gaps. Each blocker b between the start and n forces the crossing
b-1 → b+1, which cuts the interval into free gaps. g is the length gathered so far. -/
def gapsAux (B : Blocks) (n : ℕ) : ℕ → ℕ → List ℕ
  | 0, g => [g]
  | 1, g => [g + 1]
  | d + 2, g =>
    if B (n - (d + 1)) then g :: gapsAux B n d 0 else gapsAux B n (d + 1) (g + 1)

/-- Lengths of the free gaps between 1 and n. -/
def gaps (B : Blocks) (n : ℕ) : List ℕ := gapsAux B n (n - 1) 0

/-- The blocked counts strictly between 1 and n. -/
def blockers (B : Blocks) (n : ℕ) : Finset ℕ := (Finset.Ioo 1 n).filter (fun k => B k = true)

/-- Number of odd-length gaps. -/
def oddGaps (gs : List ℕ) : ℕ := (gs.map (· % 2)).sum

/-- Exact distance: one forced T per blocker plus the best cover of each gap. -/
def formula (B : Blocks) (n : ℕ) : ℕ := (blockers B n).card + ((gaps B n).map halfCeil).sum

/-- Cost of a gap list, used internally. -/
def gcost : List ℕ → ℕ
  | [] => 0
  | [g] => halfCeil g
  | g :: g' :: gs => halfCeil g + 1 + gcost (g' :: gs)

def bump (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | g :: gs => (g + c) :: gs

theorem gapsAux_ne (B : Blocks) (n : ℕ) : ∀ d g, gapsAux B n d g ≠ []
  | 0, g => by simp [gapsAux]
  | 1, g => by simp [gapsAux]
  | d + 2, g => by
    rw [gapsAux]; split_ifs
    · simp
    · exact gapsAux_ne B n (d + 1) (g + 1)

theorem gapsAux_add (B : Blocks) (n c : ℕ) : ∀ d g, gapsAux B n d (g + c) = bump c (gapsAux B n d g)
  | 0, g => by simp [gapsAux, bump]
  | 1, g => by simp [gapsAux, bump]; omega
  | d + 2, g => by
    rw [gapsAux, gapsAux]; split_ifs
    · rfl
    · rw [show g + c + 1 = g + 1 + c by omega]; exact gapsAux_add B n c (d + 1) (g + 1)

theorem gcost_bump2 (gs : List ℕ) (h : gs ≠ []) : gcost (bump 2 gs) = gcost gs + 1 := by
  match gs, h with
  | [g], _ => simp only [bump, gcost, halfCeil]; omega
  | g :: g' :: gs, _ => simp only [bump, gcost, halfCeil]; omega

theorem gcost_eq (gs : List ℕ) : gcost gs = (gs.length - 1) + (gs.map halfCeil).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => simp [gcost]
    | cons g' gs =>
      rw [gcost, ih]; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem two_gcost (gs : List ℕ) (h : gs ≠ []) :
    2 * gcost gs = gs.sum + 2 * (gs.length - 1) + oddGaps gs := by
  induction gs with
  | nil => exact absurd rfl h
  | cons g gs ih =>
    cases gs with
    | nil => simp [gcost, oddGaps, halfCeil]; omega
    | cons g' gs =>
      have := ih (by simp)
      rw [gcost]; simp only [oddGaps, halfCeil, List.length_cons, List.map_cons, List.sum_cons] at *
      omega

theorem oddGaps_le (gs : List ℕ) : oddGaps gs ≤ gs.length := by
  induction gs with
  | nil => exact le_refl _
  | cons g gs ih =>
    simp only [oddGaps, List.length_cons, List.map_cons, List.sum_cons] at *; omega

theorem gapsAux_sum (B : Blocks) (n : ℕ) :
    ∀ d g, (gapsAux B n d g).sum + 2 * ((gapsAux B n d g).length - 1) = g + d
  | 0, g => by simp [gapsAux]
  | 1, g => by simp [gapsAux]
  | d + 2, g => by
    rw [gapsAux]; split_ifs
    · have := gapsAux_sum B n d 0
      have hne := List.length_pos_iff.mpr (gapsAux_ne B n d 0)
      simp only [List.sum_cons, List.length_cons]; omega
    · have := gapsAux_sum B n (d + 1) (g + 1); omega

/-- Count of blockers in the d - 1 counts strictly inside the remaining interval. -/
def cntAux (B : Blocks) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | d + 2 => (if B (n - (d + 1)) then 1 else 0) + cntAux B n (d + 1)

theorem gapsAux_len (B : Blocks) (n : ℕ) :
    ∀ d g, d ≤ n → B n = false → NoWall B (n - d) n →
      (gapsAux B n d g).length = cntAux B n d + 1
  | 0, g, _, _, _ => by simp [gapsAux, cntAux]
  | 1, g, _, _, _ => by simp [gapsAux, cntAux]
  | d + 2, g, hd, hn, hw => by
    rw [gapsAux, cntAux]
    cases hb : B (n - (d + 1))
    · simp only [Bool.false_eq_true, if_false, Nat.zero_add]
      exact gapsAux_len B n (d + 1) (g + 1) (by omega) hn (fun j h1 h2 => hw j (by omega) h2)
    · simp only [if_true, List.length_cons]
      have hnext : B (n - d) = false := by
        cases h2 : B (n - d)
        · rfl
        · exfalso
          rcases Nat.eq_zero_or_pos d with rfl | hpos
          · simp only [Nat.sub_zero] at h2; rw [h2] at hn; exact absurd hn (by simp)
          · apply hw (n - (d + 1)) (by omega) (by omega)
            exact ⟨hb, by rw [show n - (d + 1) + 1 = n - d by omega]; exact h2⟩
      have := gapsAux_len B n d 0 (by omega) hn (fun j h1 h2 => hw j (by omega) h2)
      have hc : cntAux B n (d + 1) = cntAux B n d := by
        cases d with
        | zero => rfl
        | succ e =>
          rw [cntAux, show n - (e + 1) = n - (e + 1) from rfl, hnext]; simp
      omega

theorem cntAux_eq (B : Blocks) (n : ℕ) :
    ∀ d, d ≤ n → cntAux B n d = ((Finset.Ioo (n - d) n).filter (fun k => B k = true)).card
  | 0, _ => by simp [cntAux]
  | 1, hd => by
    have : Finset.Ioo (n - 1) n = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    simp [cntAux, this]
  | d + 2, hd => by
    have hs : Finset.Ioo (n - (d + 2)) n = insert (n - (d + 1)) (Finset.Ioo (n - (d + 1)) n) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [cntAux, cntAux_eq B n (d + 1) (by omega), hs, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · simp

theorem routeAux_gcost (B : Blocks) (n : ℕ) :
    ∀ d r, d ≤ n → routeAux B n d = some r → r.length = gcost (gapsAux B n d 0) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro r hd hr
    match d, hr, ih, hd with
    | 0, hr, _, _ => simp only [routeAux] at hr; cases hr; rfl
    | 1, hr, _, _ =>
      simp only [routeAux] at hr; split_ifs at hr; cases hr; rfl
    | d + 2, hr, ih, hd =>
      rw [routeAux] at hr
      split_ifs at hr with hT hD
      · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp hr
        have := ih d (by omega) r' (by omega) h'
        rw [List.length_cons, this, gapsAux]
        cases hb : B (n - (d + 1))
        · simp only [Bool.false_eq_true, if_false]
          have e : gapsAux B n (d + 1) (0 + 1) = gapsAux B n d (0 + 2) := by
            cases d with
            | zero => rfl
            | succ e => rw [gapsAux, hT]; rfl
          rw [e, gapsAux_add B n 2 d 0, gcost_bump2 _ (gapsAux_ne B n d 0)]
        · simp only [if_true]
          have hne := gapsAux_ne B n d 0
          generalize gapsAux B n d 0 = gs at *
          cases gs with
          | nil => exact absurd rfl hne
          | cons g gs => simp [gcost, halfCeil]; omega
      · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp hr
        have := ih (d + 1) (by omega) r' (by omega) h'
        rw [List.length_cons, this, gapsAux, hD]
        simp only [Bool.false_eq_true, if_false]
        have hb : B (n - d) = true := by simpa using hT
        cases d with
        | zero =>
          simp only [Nat.sub_zero] at hb
          simp [routeAux, hb] at h'
        | succ e =>
          rw [gapsAux, gapsAux, hb]
          simp only [if_true]
          have hne := gapsAux_ne B n e 0
          generalize gapsAux B n e 0 = gs at *
          cases gs with
          | nil => exact absurd rfl hne
          | cons g gs => simp only [gcost, halfCeil]; omega

theorem bdist_gcost {B : Blocks} {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    bdist B 1 n = gcost (gaps B n) ∧ 1 ≤ n := by
  obtain ⟨r, hr, hrr, _, he⟩ := route_optimal B h1 h
  have hn : 1 ≤ n := by rw [← hrr.2]; simp only [run]; omega
  simp only [route, hn, if_true] at hr
  exact ⟨he ▸ routeAux_gcost B n _ r (by omega) hr, hn⟩

theorem gaps_length {B : Blocks} {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    (gaps B n).length = (blockers B n).card + 1 := by
  have hn := (bdist_gcost h1 h).2
  obtain ⟨hB, hw⟩ := (reachable_iff' B hn h1).mp h
  have e : n - (n - 1) = 1 := by omega
  unfold gaps blockers
  rw [gapsAux_len B n (n - 1) 0 (by omega) hB (by rwa [e]), cntAux_eq B n _ (by omega), e]

/-- The gaps and the forced crossings tile [1, n]. -/
theorem gaps_sum {B : Blocks} {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    (gaps B n).sum + 2 * (blockers B n).card = n - 1 := by
  have := gapsAux_sum B n (n - 1) 0
  have hl := gaps_length h1 h
  unfold gaps at *
  rw [hl] at this; simpa using this

/-- 1c. Exact formula for the blocked distance. -/
theorem bdist_formula {B : Blocks} {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    bdist B 1 n = formula B n := by
  rw [(bdist_gcost h1 h).1, gcost_eq, gaps_length h1 h]; rfl

/-- Equivalent form: 2 · distance = (n - 1) + number of odd gaps. -/
theorem two_bdist {B : Blocks} {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    2 * bdist B 1 n = (n - 1) + oddGaps (gaps B n) := by
  have := two_gcost (gaps B n) (gapsAux_ne B n (n - 1) 0)
  rw [(bdist_gcost h1 h).1, ← gaps_sum h1 h, this, gaps_length h1 h]; rfl

/-- 1c. Exact number of extra steps over ⌈(n-1)/2⌉: half the number of odd gaps. -/
theorem extra_steps {B : Blocks} {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    bdist B 1 n - halfCeil (n - 1) = oddGaps (gaps B n) / 2 := by
  have := two_bdist h1 h; unfold halfCeil; omega

/-- 1c. Bound in terms of the number m of blockers alone: at most ⌈m/2⌉ extra steps. -/
theorem extra_steps_le {B : Blocks} {n : ℕ} (h1 : B 1 = false) (h : Reachable B n) :
    bdist B 1 n - halfCeil (n - 1) ≤ halfCeil (blockers B n).card := by
  have := two_bdist h1 h
  have := oddGaps_le (gaps B n)
  have := gaps_length h1 h
  unfold halfCeil; omega


/-! ## 2. Tolls and per-node costs: dynamic programming -/

/-- Cost of a word from a, where eD v is the cost of entering v by D and
eT v the cost of entering v by T. -/
noncomputable def ecost (eD eT : ℕ → ℝ) : ℕ → Word → ℝ
  | _, [] => 0
  | a, .D :: w => eD (a + 1) + ecost eD eT (a + 1) w
  | a, .T :: w => eT (a + 2) + ecost eD eT (a + 2) w

/-- The same cost on paths. -/
noncomputable def pcost (eD eT : ℕ → ℝ) : {a b : ℕ} → Path a b → ℝ
  | _, _, .nil _ => 0
  | _, _, @Path.d a _ p => eD (a + 1) + pcost eD eT p
  | _, _, @Path.t a _ p => eT (a + 2) + pcost eD eT p

theorem ecost_toWord (eD eT : ℕ → ℝ) {a b : ℕ} (p : Path a b) :
    ecost eD eT a p.toWord = pcost eD eT p := by
  induction p with
  | nil => rfl
  | d p ih => simp only [Path.toWord, ecost, pcost, ih]
  | t p ih => simp only [Path.toWord, ecost, pcost, ih]

/-- Costs of all paths from 1 to n. -/
def ecosts (eD eT : ℕ → ℝ) (n : ℕ) : Set ℝ := {c | ∃ p : Path 1 n, pcost eD eT p = c}

/-- Rolling table: dpPair k = (best cost to k+1, best cost to k+2). -/
noncomputable def dpPair (eD eT : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, eD 2)
  | k + 1 =>
    let p := dpPair eD eT k
    (p.2, min (p.2 + eD (k + 3)) (p.1 + eT (k + 3)))

/-- The dynamic program: best cost from 1 to n. -/
noncomputable def dp (eD eT : ℕ → ℝ) (n : ℕ) : ℝ := (dpPair eD eT (n - 1)).1

theorem dp_one (eD eT : ℕ → ℝ) : dp eD eT 1 = 0 := rfl

theorem dp_two (eD eT : ℕ → ℝ) : dp eD eT 2 = eD 2 := rfl

theorem dp_succ (eD eT : ℕ → ℝ) (k : ℕ) : dp eD eT (k + 2) = (dpPair eD eT k).2 := rfl

/-- The recurrence: best(k) = min(best(k-1) + eD k, best(k-2) + eT k). -/
theorem dp_rec (eD eT : ℕ → ℝ) (k : ℕ) :
    dp eD eT (k + 3) = min (dp eD eT (k + 2) + eD (k + 3)) (dp eD eT (k + 1) + eT (k + 3)) := rfl

theorem dp_le_pcost (eD eT : ℕ → ℝ) {a b : ℕ} (p : Path a b) (ha : 1 ≤ a) :
    dp eD eT b ≤ dp eD eT a + pcost eD eT p := by
  induction p with
  | nil => simp [pcost]
  | @d a b p ih =>
    have h := ih (by omega)
    have hs : dp eD eT (a + 1) ≤ dp eD eT a + eD (a + 1) := by
      match a, ha with
      | 1, _ => simp [dp_one, dp_two]
      | k + 2, _ => rw [dp_rec]; exact min_le_left _ _
    simp only [pcost]; linarith
  | @t a b p ih =>
    have h := ih (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have hs : dp eD eT (k + 1 + 2) ≤ dp eD eT (k + 1) + eT (k + 1 + 2) := by
      rw [show k + 1 + 2 = k + 3 from rfl, dp_rec]; exact min_le_right _ _
    simp only [pcost]; linarith

theorem ecost_append (eD eT : ℕ → ℝ) (a : ℕ) (u v : Word) :
    ecost eD eT a (u ++ v) = ecost eD eT a u + ecost eD eT (run a u) v := by
  induction u generalizing a with
  | nil => simp [ecost, run, gain]
  | cons s u ih =>
    rw [run_cons]
    cases s <;> simp only [List.cons_append, ecost, Split.gain, ih] <;> ring

theorem dp_attained (eD eT : ℕ → ℝ) :
    ∀ n, 1 ≤ n → ∃ w, run 1 w = n ∧ ecost eD eT 1 w = dp eD eT n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, hn, ih with
    | 1, _, _ => exact ⟨[], rfl, rfl⟩
    | 2, _, _ => exact ⟨[.D], rfl, by simp [ecost, dp_two]⟩
    | k + 3, _, ih =>
      rw [dp_rec]
      rcases min_choice (dp eD eT (k + 2) + eD (k + 3)) (dp eD eT (k + 1) + eT (k + 3)) with h | h
      · obtain ⟨w, hw, hc⟩ := ih (k + 2) (by omega) (by omega)
        refine ⟨w ++ [.D], ?_, ?_⟩
        · simp only [run, gain_append, gain, Split.gain] at *; omega
        · rw [h, ecost_append, hc, hw]; simp [ecost]
      · obtain ⟨w, hw, hc⟩ := ih (k + 1) (by omega) (by omega)
        refine ⟨w ++ [.T], ?_, ?_⟩
        · simp only [run, gain_append, gain, Split.gain] at *; omega
        · rw [h, ecost_append, hc, hw]; simp [ecost]

/-- 2. The DP equals the minimum cost over all paths. -/
theorem dp_isLeast (eD eT : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (ecosts eD eT n) (dp eD eT n) := by
  constructor
  · obtain ⟨w, hw, hc⟩ := dp_attained eD eT n hn
    exact ⟨Path.ofWord 1 n w hw, by rw [← ecost_toWord, Path.toWord_ofWord, hc]⟩
  · rintro c ⟨p, rfl⟩
    simpa [dp_one] using dp_le_pcost eD eT p (le_refl 1)

/-- Toll model: move costs cD, cT plus toll v for entering v. -/
noncomputable def tollDP (cD cT : ℝ) (toll : ℕ → ℝ) (n : ℕ) : ℝ :=
  dp (fun v => cD + toll v) (fun v => cT + toll v) n

theorem tollDP_isLeast (cD cT : ℝ) (toll : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (ecosts (fun v => cD + toll v) (fun v => cT + toll v) n) (tollDP cD cT toll n) :=
  dp_isLeast _ _ hn

theorem pcost_const (cD cT : ℝ) {a b : ℕ} (p : Path a b) :
    pcost (fun _ => cD) (fun _ => cT) p = p.weight cD cT := by
  induction p with
  | nil => rfl
  | d p ih => simp only [pcost, Path.weight, ih]
  | t p ih => simp only [pcost, Path.weight, ih]

/-- 2. With no tolls the DP reduces to the closed form of ShortestRoute. -/
theorem tollDP_no_toll {cD cT : ℝ} (hD : 0 < cD) (hT : 0 < cT) {n : ℕ} (hn : 1 ≤ n) :
    tollDP cD cT (fun _ => 0) n = bestCost cD cT (n - 1) := by
  have h := tollDP_isLeast cD cT (fun _ => 0) hn
  simp only [add_zero] at h
  have e : ecosts (fun _ => cD) (fun _ => cT) n = pathCosts cD cT 1 n := by
    simp only [ecosts, pathCosts, pcost_const]
  rw [e] at h
  exact h.unique (weighted_closed_form hD hT hn)

/-- With unit costs and no tolls the DP is the distance of Theorem 1. -/
theorem tollDP_unit {n : ℕ} (hn : 1 ≤ n) :
    tollDP 1 1 (fun _ => 0) n = (dist 1 n : ℝ) := by
  rw [tollDP_no_toll one_pos one_pos hn, dist_eq hn]
  unfold bestCost halfCeil
  rw [min_eq_left (by norm_num)]; push_cast; ring

/-- The earlier toll counterexample: toll 2 on count 3, target 6. -/
theorem example_toll :
    let toll : ℕ → ℝ := fun v => if v = 3 then 2 else 0
    tollDP 1 1 toll 6 = 3 ∧
      ecost (fun v => 1 + toll v) (fun v => 1 + toll v) 1 (greedy 5) = 5 := by
  intro toll
  constructor
  · apply le_antisymm
    · have hm : (3 : ℝ) ∈ ecosts (fun v => 1 + toll v) (fun v => 1 + toll v) 6 :=
        ⟨Path.d (Path.t (Path.t (Path.nil 6))), by norm_num [pcost, toll]⟩
      exact (tollDP_isLeast 1 1 toll (n := 6) (by omega)).2 hm
    · obtain ⟨w, hw, hc⟩ := dp_attained (fun v => 1 + toll v) (fun v => 1 + toll v) 6 (by omega)
      have low : ∀ a (w : Word), (w.length : ℝ) ≤ ecost (fun v => 1 + toll v) (fun v => 1 + toll v) a w := by
        intro a w
        induction w generalizing a with
        | nil => simp [ecost]
        | cons s w ih =>
          cases s <;> simp only [ecost, List.length_cons] at * <;> push_cast
          · have := ih (a + 1); have : 0 ≤ toll (a + 1) := by simp only [toll]; split_ifs <;> norm_num
            linarith
          · have := ih (a + 2); have : 0 ≤ toll (a + 2) := by simp only [toll]; split_ifs <;> norm_num
            linarith
      have h3 : 3 ≤ w.length := lower_bound w hw
      have h3' : (3 : ℝ) ≤ w.length := by exact_mod_cast h3
      unfold tollDP; rw [← hc]; linarith [low 1 w]
  · norm_num [greedy, ecost, toll, List.replicate]

/-! ## 3. General forward moves -/

/-- A finite collection of moves. -/
abbrev Moves := List (ℕ → ℕ)

/-- Every move strictly increases every positive count. -/
def Forward (F : Moves) : Prop := ∀ f ∈ F, ∀ k, 1 ≤ k → k < f k

/-- Walk F B a b l: a walk of l moves from a to b, never landing on a blocked count. -/
inductive Walk (F : Moves) (B : Blocks) : ℕ → ℕ → ℕ → Prop
  | nil (a : ℕ) : Walk F B a a 0
  | cons {a b l : ℕ} (f : ℕ → ℕ) (hf : f ∈ F) (hb : B (f a) = false) :
      Walk F B (f a) b l → Walk F B a b (l + 1)

def walkLengths (F : Moves) (B : Blocks) (n : ℕ) : Set ℕ := {l | Walk F B 1 n l}

theorem Walk.le {F : Moves} {B : Blocks} (hF : Forward F) {a b l : ℕ}
    (h : Walk F B a b l) (ha : 1 ≤ a) : a ≤ b := by
  induction h with
  | nil => exact le_refl _
  | cons f hf _ _ ih => have := hF f hf _ ha; have := ih (by omega); omega

theorem Walk.snoc {F : Moves} {B : Blocks} {a b l : ℕ} (h : Walk F B a b l)
    {f : ℕ → ℕ} (hf : f ∈ F) (hb : B (f b) = false) : Walk F B a (f b) (l + 1) := by
  induction h with
  | nil => exact .cons f hf hb (.nil _)
  | cons g hg hc _ ih => exact .cons g hg hc (ih hb)

theorem Walk.unsnoc {F : Moves} {B : Blocks} {a b l : ℕ} (h : Walk F B a b l) :
    (a = b ∧ l = 0) ∨ ∃ u l', l = l' + 1 ∧ Walk F B a u l' ∧ (∃ f ∈ F, f u = b) ∧ B b = false := by
  induction h with
  | nil a => exact Or.inl ⟨rfl, rfl⟩
  | cons f hf hb _ ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨u, l', rfl, hw, hs, hc⟩
    · exact ⟨_, 0, rfl, .nil _, ⟨f, hf, rfl⟩, hb⟩
    · exact ⟨u, l' + 1, rfl, .cons f hf hb hw, hs, hc⟩

/-- Minimum of two optional distances; none means unreachable. -/
def omin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | some x, none => some x
  | some x, some y => some (min x y)

/-- o is the least element of the predicate P, or none if P is empty. -/
def Spec (P : ℕ → Prop) (o : Option ℕ) : Prop :=
  (∀ d, o = some d → P d ∧ ∀ e, P e → d ≤ e) ∧ (o = none → ∀ e, ¬ P e)

theorem Spec.congr {P Q : ℕ → Prop} {o : Option ℕ} (h : Spec P o) (e : ∀ d, P d ↔ Q d) :
    Spec Q o := by
  have : P = Q := funext fun d => propext (e d)
  exact this ▸ h

theorem spec_none : Spec (fun _ => False) none := ⟨fun _ h => by simp at h, fun _ _ h => h⟩

theorem omin_spec {P Q : ℕ → Prop} {x y : Option ℕ} (hx : Spec P x) (hy : Spec Q y) :
    Spec (fun e => P e ∨ Q e) (omin x y) := by
  cases x with
  | none => exact hy.congr fun e => ⟨Or.inr, fun h => h.resolve_left (hx.2 rfl e)⟩
  | some a =>
    obtain ⟨ha, hla⟩ := hx.1 a rfl
    cases y with
    | none => exact hx.congr fun e => ⟨Or.inl, fun h => h.resolve_right (hy.2 rfl e)⟩
    | some b =>
      obtain ⟨hb, hlb⟩ := hy.1 b rfl
      refine ⟨fun d hd => ?_, fun h => by simp [omin] at h⟩
      simp only [omin, Option.some.injEq] at hd; subst hd
      refine ⟨?_, ?_⟩
      · rcases min_choice a b with h | h <;> rw [h]
        · exact Or.inl ha
        · exact Or.inr hb
      · rintro e (he | he)
        · exact le_trans (min_le_left _ _) (hla e he)
        · exact le_trans (min_le_right _ _) (hlb e he)

theorem succ_spec {P : ℕ → Prop} {x : Option ℕ} (hx : Spec P x) :
    Spec (fun e => ∃ d, e = d + 1 ∧ P d) (x.map (· + 1)) := by
  cases x with
  | none => exact ⟨fun _ h => by simp at h, fun _ _ ⟨d, _, hd⟩ => hx.2 rfl d hd⟩
  | some a =>
    obtain ⟨ha, hl⟩ := hx.1 a rfl
    refine ⟨fun d hd => ?_, fun h => by simp at h⟩
    simp only [Option.map_some, Option.some.injEq] at hd; subst hd
    exact ⟨⟨a, rfl, ha⟩, fun e ⟨d, he, hd⟩ => he ▸ Nat.succ_le_succ (hl d hd)⟩

def stepB (F : Moves) (u v : ℕ) : Bool := F.any (fun f => f u == v)

theorem stepB_iff (F : Moves) (u v : ℕ) : stepB F u v = true ↔ ∃ f ∈ F, f u = v := by
  simp [stepB]

/-- Best entry into v from predecessors 1..m. -/
def pull (F : Moves) (look : ℕ → Option ℕ) (v : ℕ) : ℕ → Option ℕ
  | 0 => none
  | u + 1 =>
    omin (if stepB F (u + 1) v then (look (u + 1)).map (· + 1) else none) (pull F look v u)

theorem pull_spec (F : Moves) (B : Blocks) (look : ℕ → Option ℕ) (v : ℕ) :
    ∀ m, (∀ u, 1 ≤ u → u ≤ m → Spec (Walk F B 1 u) (look u)) →
      Spec (fun e => ∃ u d, 1 ≤ u ∧ u ≤ m ∧ (∃ f ∈ F, f u = v) ∧ e = d + 1 ∧ Walk F B 1 u d)
        (pull F look v m)
  | 0, _ => spec_none.congr fun e => ⟨False.elim, fun ⟨u, _, h1, h2, _⟩ => by omega⟩
  | m + 1, hl => by
    have ih := pull_spec F B look v m (fun u h1 h2 => hl u h1 (by omega))
    rw [pull]
    by_cases hs : stepB F (m + 1) v = true
    · rw [if_pos hs]
      refine (omin_spec (succ_spec (hl (m + 1) (by omega) le_rfl)) ih).congr fun e => ⟨?_, ?_⟩
      · rintro (⟨d, rfl, hd⟩ | ⟨u, d, h1, h2, h3⟩)
        · exact ⟨m + 1, d, by omega, le_rfl, (stepB_iff F _ _).mp hs, rfl, hd⟩
        · exact ⟨u, d, h1, by omega, h3⟩
      · rintro ⟨u, d, h1, h2, h3, rfl, hd⟩
        rcases Nat.eq_or_lt_of_le h2 with rfl | h4
        · exact Or.inl ⟨d, rfl, hd⟩
        · exact Or.inr ⟨u, d, h1, by omega, h3, rfl, hd⟩
    · rw [if_neg hs]
      refine (omin_spec spec_none ih).congr fun e => ⟨?_, ?_⟩
      · rintro (h | ⟨u, d, h1, h2, h3⟩)
        · exact h.elim
        · exact ⟨u, d, h1, by omega, h3⟩
      · rintro ⟨u, d, h1, h2, h3, rfl, hd⟩
        rcases Nat.eq_or_lt_of_le h2 with rfl | h4
        · exact absurd ((stepB_iff F _ _).mpr h3) hs
        · exact Or.inr ⟨u, d, h1, by omega, h3, rfl, hd⟩

/-- Table lookup: the head of t is the entry for count top. -/
def look (t : List (Option ℕ)) (top u : ℕ) : Option ℕ := t.getD (top - u) none

/-- table F B k holds the distances to 1..k+1, filled in increasing order. -/
def table (F : Moves) (B : Blocks) : ℕ → List (Option ℕ)
  | 0 => [some 0]
  | k + 1 =>
    let t := table F B k
    (if B (k + 2) then none else pull F (look t (k + 1)) (k + 2) (k + 1)) :: t

/-- The general DP over 1..n. -/
def gdp (F : Moves) (B : Blocks) (n : ℕ) : Option ℕ := (table F B (n - 1)).headD none

theorem table_spec {F : Moves} (hF : Forward F) (B : Blocks) :
    ∀ k u, 1 ≤ u → u ≤ k + 1 → Spec (Walk F B 1 u) (look (table F B k) (k + 1) u)
  | 0, u, h1, h2 => by
    obtain rfl : u = 1 := by omega
    exact ⟨fun d hd => by
      simp [table, look] at hd; subst hd; exact ⟨.nil 1, fun _ _ => Nat.zero_le _⟩,
      fun h => by simp [table, look] at h⟩
  | k + 1, u, h1, h2 => by
    have ih := table_spec hF B k
    rcases Nat.eq_or_lt_of_le h2 with rfl | h3
    · simp only [look, Nat.sub_self, table, List.getD_cons_zero]
      have back : ∀ e, Walk F B 1 (k + 1 + 1) e ↔ B (k + 2) = false ∧
          ∃ u d, 1 ≤ u ∧ u ≤ k + 1 ∧ (∃ f ∈ F, f u = k + 2) ∧ e = d + 1 ∧ Walk F B 1 u d := by
        intro e
        constructor
        · intro hw
          rcases hw.unsnoc with ⟨h, _⟩ | ⟨u, d, rfl, hu, ⟨f, hf, hfu⟩, hb⟩
          · omega
          · have := hu.le hF le_rfl
            have := hF f hf u this
            exact ⟨hb, u, d, by omega, by omega, ⟨f, hf, hfu⟩, rfl, hu⟩
        · rintro ⟨hb, u, d, _, _, ⟨f, hf, hfu⟩, rfl, hu⟩
          have := hu.snoc hf (hfu ▸ hb)
          rwa [hfu] at this
      cases hb : B (k + 2)
      · simp only [Bool.false_eq_true, if_false]
        exact (pull_spec F B _ (k + 2) (k + 1) ih).congr fun e => by
          rw [back]; simp [hb]
      · simp only [if_true]
        exact spec_none.congr fun e => by rw [back]; simp [hb]
    · have e : k + 1 + 1 - u = (k + 1 - u) + 1 := by omega
      simp only [look, table, e, List.getD_cons_succ]
      exact ih u h1 (by omega)

theorem gdp_spec {F : Moves} (hF : Forward F) (B : Blocks) {n : ℕ} (hn : 1 ≤ n) :
    Spec (Walk F B 1 n) (gdp F B n) := by
  have := table_spec hF B (n - 1) n hn (by omega)
  rw [show n - 1 + 1 = n by omega] at this
  unfold gdp
  unfold look at this
  rw [Nat.sub_self] at this
  revert this
  cases table F B (n - 1) <;> exact id

/-- 3. The DP over 1..n returns the true shortest distance. -/
theorem gdp_isLeast {F : Moves} (hF : Forward F) (B : Blocks) {n d : ℕ} (hn : 1 ≤ n)
    (h : gdp F B n = some d) : IsLeast (walkLengths F B n) d :=
  (gdp_spec hF B hn).1 d h

/-- 3. The DP returns none exactly when n is unreachable. -/
theorem gdp_none_iff {F : Moves} (hF : Forward F) (B : Blocks) {n : ℕ} (hn : 1 ≤ n) :
    gdp F B n = none ↔ walkLengths F B n = ∅ := by
  have hs := gdp_spec hF B hn
  constructor
  · intro h; exact Set.eq_empty_iff_forall_notMem.mpr (hs.2 h)
  · intro h
    cases hg : gdp F B n with
    | none => rfl
    | some d =>
      have : d ∈ walkLengths F B n := (hs.1 d hg).1
      rw [h] at this; exact this.elim

/-- No open count blocked. -/
def noBlocks : Blocks := fun _ => false

/-- The D, T, X moves. -/
inductive Move where
  | D | T | X
  deriving DecidableEq, Repr

def Move.app : Move → ℕ → ℕ
  | .D, k => k + 1
  | .T, k => k + 2
  | .X, k => 2 * k

def dtx : Moves := [Move.D.app, Move.T.app, Move.X.app]

theorem dtx_forward : Forward dtx := by
  intro f hf k hk
  simp only [dtx, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> simp only [Move.app] <;> omega

theorem dtx_gdp_isLeast {n d : ℕ} (hn : 1 ≤ n) (h : gdp dtx noBlocks n = some d) :
    IsLeast (walkLengths dtx noBlocks n) d := gdp_isLeast dtx_forward _ hn h

def exec : ℕ → List Move → ℕ
  | a, [] => a
  | a, m :: w => exec (m.app a) w

theorem exec_walk (a : ℕ) (w : List Move) : Walk dtx noBlocks a (exec a w) w.length := by
  induction w generalizing a with
  | nil => exact .nil a
  | cons m w ih => exact .cons m.app (by cases m <;> simp [dtx]) rfl (ih _)

/-- 3. DX lands on 4 and XD on 3. -/
theorem dx_xd : exec 1 [.D, .X] = 4 ∧ exec 1 [.X, .D] = 3 := ⟨rfl, rfl⟩

/-- 3. Order independence fails once X is available. -/
theorem not_order_independent :
    ¬ ∀ u v : List Move, u.Perm v → exec 1 u = exec 1 v :=
  fun h => absurd (h [.D, .X] [.X, .D] (List.Perm.swap _ _ _)) (by decide)

/-- The earlier counterexample: TTX reaches 10 in 3 moves and that is optimal. -/
theorem example_ten : exec 1 [.T, .T, .X] = 10 ∧ exec 1 [.T, .X, .T, .T] = 10 ∧
    IsLeast (walkLengths dtx noBlocks 10) 3 :=
  ⟨rfl, rfl, dtx_gdp_isLeast (by omega) (by decide)⟩

/-! ### Lower bounds -/

/-- If every move grows k + c by at most a factor r, l moves grow it by at most r^l. -/
theorem walk_growth {F : Moves} {B : Blocks} (hF : Forward F) (r c : ℕ)
    (hg : ∀ f ∈ F, ∀ k, 1 ≤ k → f k + c ≤ r * (k + c)) {a b l : ℕ}
    (h : Walk F B a b l) (ha : 1 ≤ a) : b + c ≤ (a + c) * r ^ l := by
  induction h with
  | nil => simp
  | @cons a b l f hf _ _ ih =>
    have h1 := hF f hf a ha
    have h2 := ih (by omega)
    calc b + c ≤ (f a + c) * r ^ l := h2
      _ ≤ (r * (a + c)) * r ^ l := Nat.mul_le_mul_right _ (hg f hf a ha)
      _ = (a + c) * r ^ (l + 1) := by ring

/-- General logarithmic lower bound. -/
theorem walk_clog_bound {F : Moves} {B : Blocks} (hF : Forward F) {r : ℕ} (_hr : 1 < r) (c : ℕ)
    (hg : ∀ f ∈ F, ∀ k, 1 ≤ k → f k + c ≤ r * (k + c)) {n l : ℕ} (h : Walk F B 1 n l) :
    Nat.clog r ((n + c + c) / (1 + c)) ≤ l := by
  apply Nat.clog_le_of_le_pow
  have := walk_growth hF r c hg h le_rfl
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_comm (r ^ l)]
  omega

theorem dtx_growth : ∀ f ∈ dtx, ∀ k, 1 ≤ k → f k + 2 ≤ 2 * (k + 2) := by
  intro f hf k hk
  simp only [dtx, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> simp only [Move.app] <;> omega

/-- With D, T, X, l moves from 1 reach at most 3·2^l - 2. -/
theorem dtx_growth_bound {n l : ℕ} (h : Walk dtx noBlocks 1 n l) : n + 2 ≤ 3 * 2 ^ l :=
  walk_growth dtx_forward 2 2 dtx_growth h le_rfl

/-- 3. log₂ lower bound for D, T, X: ⌈log₂ ⌈(n+2)/3⌉⌉ ≤ l. -/
theorem dtx_log_bound {n l : ℕ} (h : Walk dtx noBlocks 1 n l) :
    Nat.clog 2 ((n + 4) / 3) ≤ l :=
  walk_clog_bound dtx_forward (r := 2) (by omega) 2 dtx_growth h

/-- Sharper: l ≥ 1 moves reach at most 3·2^(l-1). -/
theorem dtx_reach_le {n l : ℕ} (h : Walk dtx noBlocks 1 n (l + 1)) : n ≤ 3 * 2 ^ l := by
  cases h with
  | cons f hf _ hw =>
    have hle : f 1 ≤ 3 := by
      simp only [dtx, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [Move.app]
    have hpos := dtx_forward f hf 1 le_rfl
    have key : ∀ {a b m : ℕ}, Walk dtx noBlocks a b m → 2 ≤ a → b ≤ a * 2 ^ m := by
      intro a b m hw
      induction hw with
      | nil => simp
      | @cons a b m g hg _ _ ih =>
        intro ha
        have hstep : a < g a ∧ g a ≤ 2 * a := by
          simp only [dtx, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> simp only [Move.app] <;> omega
        calc b ≤ g a * 2 ^ m := ih (by omega)
          _ ≤ (2 * a) * 2 ^ m := Nat.mul_le_mul_right _ hstep.2
          _ = a * 2 ^ (m + 1) := by ring
    exact le_trans (key hw (by omega)) (Nat.mul_le_mul_right _ hle)

/-- ⌊log₂ n⌋ ≤ l for every D/T/X walk of length l from 1 to n. -/
theorem dtx_log2_le {n l : ℕ} (h : Walk dtx noBlocks 1 n l) : Nat.log 2 n ≤ l := by
  cases l with
  | zero => cases h; simp
  | succ l =>
    have := dtx_reach_le h
    have hlt : n < 2 ^ (l + 1 + 1) := by
      have : 0 < 2 ^ l := Nat.pow_pos (by omega)
      rw [pow_succ, pow_succ]; omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow' (by omega) hlt)

end ShortestRouteBlockers


#print axioms ShortestRouteBlockers.blockedLengths_eq_paths
#print axioms ShortestRouteBlockers.clear_noWall
#print axioms ShortestRouteBlockers.run_cons
#print axioms ShortestRouteBlockers.route_self
#print axioms ShortestRouteBlockers.route_step
#print axioms ShortestRouteBlockers.route_T
#print axioms ShortestRouteBlockers.route_D
#print axioms ShortestRouteBlockers.route_sound
#print axioms ShortestRouteBlockers.route_complete
#print axioms ShortestRouteBlockers.clear_last
#print axioms ShortestRouteBlockers.route_of_exists
#print axioms ShortestRouteBlockers.reachable_iff
#print axioms ShortestRouteBlockers.reachable_iff'
#print axioms ShortestRouteBlockers.route_isSome_iff
#print axioms ShortestRouteBlockers.route_inv
#print axioms ShortestRouteBlockers.route_optimal_from
#print axioms ShortestRouteBlockers.route_optimal
#print axioms ShortestRouteBlockers.example_blocked_three
#print axioms ShortestRouteBlockers.validity_order_dependent
#print axioms ShortestRouteBlockers.blocked_lower_bound
#print axioms ShortestRouteBlockers.bdist_lower_bound
#print axioms ShortestRouteBlockers.gapsAux_ne
#print axioms ShortestRouteBlockers.gapsAux_add
#print axioms ShortestRouteBlockers.gcost_bump2
#print axioms ShortestRouteBlockers.gcost_eq
#print axioms ShortestRouteBlockers.two_gcost
#print axioms ShortestRouteBlockers.oddGaps_le
#print axioms ShortestRouteBlockers.gapsAux_sum
#print axioms ShortestRouteBlockers.gapsAux_len
#print axioms ShortestRouteBlockers.cntAux_eq
#print axioms ShortestRouteBlockers.routeAux_gcost
#print axioms ShortestRouteBlockers.bdist_gcost
#print axioms ShortestRouteBlockers.gaps_length
#print axioms ShortestRouteBlockers.gaps_sum
#print axioms ShortestRouteBlockers.bdist_formula
#print axioms ShortestRouteBlockers.two_bdist
#print axioms ShortestRouteBlockers.extra_steps
#print axioms ShortestRouteBlockers.extra_steps_le
#print axioms ShortestRouteBlockers.ecost_toWord
#print axioms ShortestRouteBlockers.dp_one
#print axioms ShortestRouteBlockers.dp_two
#print axioms ShortestRouteBlockers.dp_succ
#print axioms ShortestRouteBlockers.dp_rec
#print axioms ShortestRouteBlockers.dp_le_pcost
#print axioms ShortestRouteBlockers.ecost_append
#print axioms ShortestRouteBlockers.dp_attained
#print axioms ShortestRouteBlockers.dp_isLeast
#print axioms ShortestRouteBlockers.tollDP_isLeast
#print axioms ShortestRouteBlockers.pcost_const
#print axioms ShortestRouteBlockers.tollDP_no_toll
#print axioms ShortestRouteBlockers.tollDP_unit
#print axioms ShortestRouteBlockers.example_toll
#print axioms ShortestRouteBlockers.Walk.le
#print axioms ShortestRouteBlockers.Walk.snoc
#print axioms ShortestRouteBlockers.Walk.unsnoc
#print axioms ShortestRouteBlockers.Spec.congr
#print axioms ShortestRouteBlockers.spec_none
#print axioms ShortestRouteBlockers.omin_spec
#print axioms ShortestRouteBlockers.succ_spec
#print axioms ShortestRouteBlockers.stepB_iff
#print axioms ShortestRouteBlockers.pull_spec
#print axioms ShortestRouteBlockers.table_spec
#print axioms ShortestRouteBlockers.gdp_spec
#print axioms ShortestRouteBlockers.gdp_isLeast
#print axioms ShortestRouteBlockers.gdp_none_iff
#print axioms ShortestRouteBlockers.dtx_forward
#print axioms ShortestRouteBlockers.dtx_gdp_isLeast
#print axioms ShortestRouteBlockers.exec_walk
#print axioms ShortestRouteBlockers.dx_xd
#print axioms ShortestRouteBlockers.not_order_independent
#print axioms ShortestRouteBlockers.example_ten
#print axioms ShortestRouteBlockers.walk_growth
#print axioms ShortestRouteBlockers.walk_clog_bound
#print axioms ShortestRouteBlockers.dtx_growth
#print axioms ShortestRouteBlockers.dtx_growth_bound
#print axioms ShortestRouteBlockers.dtx_log_bound
#print axioms ShortestRouteBlockers.dtx_reach_le
#print axioms ShortestRouteBlockers.dtx_log2_le
