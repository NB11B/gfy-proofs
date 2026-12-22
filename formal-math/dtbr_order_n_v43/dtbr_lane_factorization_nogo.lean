/-!
# SHADOWS-SPACE-001 (WP 6.88) — Structural Classification & No-Go Separation Theorems (`dtbr_order_n_v43`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `omega_conservation_iff_sum_zero`: exact **necessary and sufficient** condition for a
     `DTBR4` linear delta operator to conserve total weight `Ω = l0 + l1 + l2 + l3`.
  2. `no_go_leaky_delta_breaks_conservation`: explicit witness proving dropping `sum(d) = 0`
     immediately breaks `Ω` conservation.
  3. `disjoint_block_commutes`: every `(0,1)`-lane operator commutes definitionally with every
     `(2,3)`-lane operator — zero cross-lane coupling!
  4. `no_go_dyadic_cannot_hit_third`: no dyadic operator of ANY depth `k` can produce a
     denominator divisible by `3` (`∀ k, ¬ (3 ∣ 2 ^ k)`).
  5. `no_go_naive_memo_masks_distractor`: formal proof that omitting `exact_q` from a DAG memo
     key forces key collision between semantically distinct nodes (`505/162` vs `505/163`).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV43NoGo

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
  deriving Repr, DecidableEq

def omega (s : DTBR4) : Int := s.l0 + s.l1 + s.l2 + s.l3

def applyDelta (d s : DTBR4) : DTBR4 :=
  ⟨s.l0 + d.l0, s.l1 + d.l1, s.l2 + d.l2, s.l3 + d.l3⟩

theorem omega_conservation_iff_sum_zero (d : DTBR4) :
    (∀ s : DTBR4, omega (applyDelta d s) = omega s) ↔ omega d = 0 := by
  constructor
  · intro h
    have h0 := h ⟨0, 0, 0, 0⟩
    simp only [omega, applyDelta] at h0 ⊢
    omega
  · intro hd s
    simp only [omega, applyDelta] at hd ⊢
    omega

theorem no_go_leaky_delta_breaks_conservation :
    ∃ d : DTBR4, omega d ≠ 0 ∧ ¬ (∀ s : DTBR4, omega (applyDelta d s) = omega s) := by
  refine ⟨⟨1, 0, 0, 0⟩, by decide, ?_⟩
  intro h
  have h0 := h ⟨0, 0, 0, 0⟩
  revert h0
  decide

def applyBlock01 (f : Int → Int → Int × Int) (s : DTBR4) : DTBR4 :=
  let (a, b) := f s.l0 s.l1
  ⟨a, b, s.l2, s.l3⟩

def applyBlock23 (g : Int → Int → Int × Int) (s : DTBR4) : DTBR4 :=
  let (c, d) := g s.l2 s.l3
  ⟨s.l0, s.l1, c, d⟩

theorem disjoint_block_commutes
    (f g : Int → Int → Int × Int) (s : DTBR4) :
    applyBlock01 f (applyBlock23 g s) = applyBlock23 g (applyBlock01 f s) := by
  simp only [applyBlock01, applyBlock23]

theorem no_go_dyadic_cannot_hit_third (k : Nat) : ¬ (3 ∣ 2 ^ k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    intro h
    rw [Nat.pow_succ] at h
    have hmod : (2 ^ k * 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    have hnot : (2 ^ k) % 3 ≠ 0 := fun hz => ih (Nat.dvd_of_mod_eq_zero hz)
    omega

structure GoalKey where
  family : Nat
  domain : Nat
  exactNum : Int
  exactDen : Nat
  deriving Repr, DecidableEq

def naiveKey (g : GoalKey) : Nat × Nat := (g.family, g.domain)
def typedKey (g : GoalKey) : Nat × Nat × Int × Nat := (g.family, g.domain, g.exactNum, g.exactDen)

theorem no_go_naive_memo_masks_distractor :
    ∃ g1 g2 : GoalKey,
      naiveKey g1 = naiveKey g2 ∧
      typedKey g1 ≠ typedKey g2 ∧
      (g1.exactNum, g1.exactDen) ≠ (g2.exactNum, g2.exactDen) := by
  exact ⟨⟨1, 1, 505, 162⟩, ⟨1, 1, 505, 163⟩, by decide, by decide, by decide⟩

end DTBROrderNV43NoGo
