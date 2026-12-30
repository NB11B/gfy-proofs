import ModelOfMath
import FrontierBIncrement
import AssumedProduct
import AssumedCircuit
import ComparatorModel

/-!
# Preregistration 001: remaining tests (N04, N06, N07, N08, N09)

Criteria are those of model-of-math/preregistration-001.md. Encodings chosen for these
tests (Grok Bot's) are stated in each section. Outcomes are judged in
model-of-math/preregistration-001-results.md.
-/

set_option autoImplicit false

namespace Prereg001Other

/-! ## N04. Product schedules and the shortest D/T word

Encoding. Receiver and donor plans are D/T trees (AssumedProduct.Plan); the product is
their substitution, whose number of splits is events r + m * events u. -/

section N04
open AssumedProduct (Plan)
open ShortestRouteBridge (halfCeil)

def shortLen (n : ℕ) : ℕ := halfCeil (n - 1)

theorem shortLen_eq_ceil (n : ℕ) : shortLen n = ⌈((n - 1 : ℕ) : ℝ) / 2⌉₊ :=
  (ShortestRouteBridge.halfCeil_eq_ceil _).symm

def prodCosts (m n : ℕ) : Set ℕ :=
  {k | ∃ r u : Plan, r.size = m ∧ u.size = n ∧ (r.subst u).events = k}

noncomputable def prodLen (m n : ℕ) : ℕ := sInf (prodCosts m n)

theorem events_ge (p : Plan) : halfCeil (p.size - 1) ≤ p.events := by
  induction p with
  | unit => decide
  | two a b iha ihb =>
    have := a.size_pos; have := b.size_pos
    simp only [Plan.size, Plan.events, halfCeil] at *; omega
  | three a b c iha ihb ihc =>
    have := a.size_pos; have := b.size_pos; have := c.size_pos
    simp only [Plan.size, Plan.events, halfCeil] at *; omega

/-- A shortest plan with n leaves. -/
def best : ℕ → Plan
  | 0 | 1 => .unit
  | 2 => .two .unit .unit
  | n + 3 => .three (best (n + 1)) .unit .unit

theorem best_spec : ∀ n, 1 ≤ n → (best n).size = n ∧ (best n).events = halfCeil (n - 1)
  | 0, h => absurd h (by decide)
  | 1, _ => by rw [best]; decide
  | 2, _ => by rw [best]; decide
  | n + 3, _ => by
    obtain ⟨a, b⟩ := best_spec (n + 1) (by omega)
    rw [best]; constructor <;> simp only [Plan.size, Plan.events, a, b, halfCeil] at *; omega

theorem prodLen_isLeast {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsLeast (prodCosts m n) (shortLen m + m * shortLen n) := by
  obtain ⟨a, b⟩ := best_spec m hm
  obtain ⟨c, d⟩ := best_spec n hn
  refine ⟨⟨_, _, a, c, by rw [Plan.events_subst, a, b, d]; rfl⟩, ?_⟩
  rintro k ⟨r, u, rfl, rfl, rfl⟩
  rw [Plan.events_subst]
  exact Nat.add_le_add (events_ge r) (Nat.mul_le_mul_left _ (events_ge u))

theorem prodLen_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    prodLen m n = shortLen m + m * shortLen n := (prodLen_isLeast hm hn).csInf_eq

/-- N04 analogy criterion: the paper's 3 × 2 takes four splits against a minimum of three. -/
theorem n04_analogy : ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ shortLen (m * n) < prodLen m n :=
  ⟨3, 2, by decide, by decide, by rw [prodLen_eq (by decide) (by decide)]; decide⟩

theorem n04_not_bridge : ¬ ∀ m n, 1 ≤ m → 1 ≤ n → prodLen m n = shortLen (m * n) := by
  intro h
  obtain ⟨m, n, hm, hn, hlt⟩ := n04_analogy
  exact hlt.ne' (h m n hm hn)
end N04

/-! ## N06. Thirds recurrence and the two-step recursion

The definitions State, denom, step and state are copied from gfy-proofs
formal-math/ShadowsSpace001Thirds.lean. -/

namespace Thirds
structure State where
  a : Nat
  b : Nat
  u : Nat
  deriving DecidableEq, Repr

def denom (n : Nat) : Nat := 4 ^ n

def step (s : State) : State :=
  { a := 4 * s.a + 2 * s.u
    b := 4 * s.b + s.u
    u := s.u }

def state : Nat → State
  | 0 => { a := 0, b := 0, u := 1 }
  | n + 1 => step (state n)
end Thirds

section N06
open FontaineMazurTheory.Local.Parameters.Symmetric (character)
open FrontierBIncrement (total total_zero character_eq_total)

def a (n : ℕ) : ℕ := (Thirds.state n).a

theorem u_one (n : ℕ) : (Thirds.state n).u = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem a_succ (n : ℕ) : a (n + 1) = 4 * a n + 2 := by
  simp only [a, Thirds.state, Thirds.step, u_one]

theorem a_closed (n : ℕ) : 3 * a n + 2 = 2 * 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [a_succ, pow_succ]; omega

/-- The sequence does satisfy a two-step recursion, so the first disjunct of the analogy
criterion is false. -/
theorem n06_recurrence (n : ℕ) : (a (n + 2) : ℤ) = 5 * a (n + 1) - 4 * a n := by
  rw [a_succ (n + 1), a_succ n]; push_cast; ring

theorem n06_not_analogy_first :
    ¬ ∀ (t d : ℤ) (_s : ℕ), ¬ ∀ n, (a (n + 2) : ℤ) = t * a (n + 1) - d * a n :=
  fun h => h 5 4 0 n06_recurrence

theorem char_five_four (m : ℕ) : 3 * character (5 : ℚ) 4 m + 1 = 4 ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [character]
  | one => norm_num [character]
  | more m ih ih' => rw [character, pow_succ]; rw [pow_succ] at ih; linear_combination 5 * ih' - 4 * ih

/-- The bridge criterion fails over ℚ (hence over ℤ): no t, d and shift match. -/
theorem n06_no_character : ¬ ∃ (t d : ℚ) (s : ℕ), ∀ n, (a n : ℚ) = character t d (n + s) := by
  rintro ⟨t, d, s, h⟩
  have hrec : ∀ n, (a (n + 2) : ℚ) = t * a (n + 1) - d * a n := fun n => by
    rw [h, h, h, show n + 2 + s = n + s + 2 by omega, show n + 1 + s = n + s + 1 by omega, character]
  have r0 : (10 : ℚ) = t * 2 - d * 0 := by exact_mod_cast hrec 0
  have r1 : (42 : ℚ) = t * 10 - d * 2 := by exact_mod_cast hrec 1
  obtain rfl : t = 5 := by linarith
  obtain rfl : d = 4 := by linarith
  have h0 := h 0
  rw [show a 0 = 0 from rfl] at h0
  have hc := char_five_four (0 + s)
  rw [← h0] at hc
  have : (1 : ℚ) < 4 ^ (0 + s + 1) := one_lt_pow₀ (by norm_num) (by omega)
  push_cast at hc; linarith

theorem n06_not_bridge :
    ¬ ((∃ (t d : ℚ) (s : ℕ), ∀ n, (a n : ℚ) = character t d (n + s)) ∨
      ∃ x y : ℚ, ∀ n, (a n : ℚ) = total x y n) := by
  rintro (h | ⟨x, y, h⟩)
  · exact n06_no_character h
  · have := h 0; rw [total_zero, show a 0 = 0 from rfl] at this; norm_num at this

open Filter Topology in
theorem tendsto_affine (c e : ℝ) : Tendsto (fun n : ℕ => c + e * (1 / 4 : ℝ) ^ n) atTop (𝓝 c) := by
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).const_mul e).const_add c

theorem char_cast (m : ℕ) : 3 * character (5 : ℝ) 4 m + 1 = 4 ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [character]
  | one => norm_num [character]
  | more m ih ih' => rw [character, pow_succ]; rw [pow_succ] at ih; linear_combination 5 * ih' - 4 * ih

open Filter Topology in
/-- Evidence on the second disjunct: aₙ/4ⁿ → 2/3, while the character with the same
recursion, normalized the same way, tends to 4/3. -/
theorem n06_limits : Tendsto (fun n => (a n : ℝ) / 4 ^ n) atTop (𝓝 (2 / 3)) ∧
    Tendsto (fun n => character (5 : ℝ) 4 n / 4 ^ n) atTop (𝓝 (4 / 3)) := by
  constructor
  · convert tendsto_affine (2 / 3) (-2 / 3) using 2 with n
    have : (3 * a n + 2 : ℝ) = 2 * 4 ^ n := by exact_mod_cast a_closed n
    rw [one_div_pow]; field_simp; linarith
  · convert tendsto_affine (4 / 3) (-1 / 3) using 2 with n
    have := char_cast n
    rw [pow_succ] at this
    rw [one_div_pow]; field_simp; linarith

/-- Both grow at the same rate: the ratio of consecutive terms tends to 4 on each side. -/
theorem n06_same_rate (n : ℕ) : (a (n + 2) : ℤ) - a (n + 1) = 4 * (a (n + 1) - a n) ∧
    character (5 : ℤ) 4 (n + 2) - character 5 4 (n + 1) =
      4 * (character 5 4 (n + 1) - character 5 4 n) := by
  refine ⟨by linear_combination n06_recurrence n, by rw [character]; ring⟩
end N06

/-! ## N07. Lossless serialization and trajectory inversion

Encoding. Parses are those of AssumedCircuit.lean. The map sends a parse to the trajectory
of its serialization. "Commutes with decoding on both sides" is read as: decoding the
trajectory returns the word, and that word parses back to the original parse. Prefix
preservation is read as: the trajectory of each prefix of the word is a prefix of the
image. -/

section N07
open AssumedCircuit (W Operand Expr ValidO ValidE encO encE Parses unique_parse_O unique_parse_E two_sorts)
open ReadoutHistoryBridge (BaryPoint forwardTrajectory forwardTrajectoryFrom invertTrajectory
  invert_trajectory_exact)

theorem traj_prefix_from (p : BaryPoint) (u v : W) :
    forwardTrajectoryFrom p u <+: forwardTrajectoryFrom p (u ++ v) := by
  induction u generalizing p with
  | nil => exact List.nil_prefix
  | cons x u ih => exact List.cons_prefix_cons.2 ⟨rfl, ih _⟩

/-- The requirements of the N07 bridge criterion for a family of parses. -/
def Corresponds {A : Type} (V : A → Prop) (enc : A → W) (F : {x // V x} → List BaryPoint) : Prop :=
  Function.Bijective (Set.rangeFactorization F) ∧
  (∀ x, invertTrajectory (F x) = some (enc x.1) ∧
    ∀ w, invertTrajectory (F x) = some w → Parses V enc w x.1) ∧
  ∀ x u, u <+: enc x.1 → forwardTrajectory u <+: F x

theorem corresponds {A : Type} {V : A → Prop} {enc : A → W}
    (huniq : ∀ w x y, Parses V enc w x → Parses V enc w y → x = y) :
    ∃ F, Corresponds V enc F ∧ ∀ x w y, invertTrajectory (F x) = some w → Parses V enc w y → y = x.1 := by
  refine ⟨fun x => forwardTrajectory (enc x.1), ⟨⟨?_, Set.rangeFactorization_surjective⟩,
    fun x => ⟨invert_trajectory_exact _, fun w hw => ?_⟩, ?_⟩, fun x w y hw hy => ?_⟩
  · intro x y h
    have := ReadoutHistoryBridge.forwardTrajectory_injective (congrArg Subtype.val h)
    exact Subtype.ext (huniq _ _ _ ⟨x.2, rfl⟩ ⟨y.2, this.symm⟩)
  · rw [invert_trajectory_exact] at hw; cases hw; exact ⟨x.2, rfl⟩
  · rintro x u ⟨v, hv⟩
    simp only [← hv]; exact traj_prefix_from _ u v
  · rw [invert_trajectory_exact] at hw; cases hw; exact huniq _ _ _ hy ⟨x.2, rfl⟩

/-- N07 bridge criterion within each declared start sort of Theorem 3. -/
theorem n07_bridge_sorted : (∃ F, Corresponds ValidO encO F) ∧ ∃ F, Corresponds ValidE encE F :=
  ⟨(corresponds fun _ _ _ => unique_parse_O).imp fun _ h => h.1,
    (corresponds fun _ _ _ => unique_parse_E).imp fun _ h => h.1⟩

def encAny : Operand ⊕ Expr → W := Sum.elim encO encE
def ValidAny : Operand ⊕ Expr → Prop := Sum.elim ValidO ValidE

open ReadoutHistoryBridge (Vec4 stepBary invertTrajectoryFrom originBary) in
theorem inv_sound (p : BaryPoint) (t : List BaryPoint) (w : W)
    (h : invertTrajectoryFrom p t = some w) : t = forwardTrajectoryFrom p w := by
  induction t generalizing p w with
  | nil => simp [invertTrajectoryFrom] at h; subst h; rfl
  | cons c t ih =>
    simp only [invertTrajectoryFrom] at h
    split_ifs at h with hs
    split at h
    · rename_i o ho
      split at h
      · rename_i os hos
        cases h
        have hc : c = stepBary p o := by
          obtain ⟨st, ⟨d, t', b, r⟩⟩ := c
          obtain ⟨ps, ⟨d0, t0, b0, r0⟩⟩ := p
          simp only [Vec4.sub] at ho
          simp only at hs
          unfold Vec4.unbasis at ho
          split at ho <;> simp at ho <;> subst ho <;>
            simp_all [stepBary, Vec4.add, Vec4.basis] <;> omega
        subst hc
        simp only [forwardTrajectoryFrom, ih _ _ hos]
      · cases h
    · cases h

/-- If parses of both sorts are pooled, no such map exists: RTTTTDBDB has a parse in each. -/
theorem n07_analogy_pooled : ¬ ∃ F, Corresponds ValidAny encAny F := by
  rintro ⟨F, ⟨hinj, -⟩, hF, -⟩
  obtain ⟨⟨hE, eE⟩, ⟨hO, eO⟩, -⟩ := two_sorts
  let x : {x // ValidAny x} := ⟨.inr (.app (.esc true true true true false) [.lit [], .lit [false]]), hE⟩
  let y : {x // ValidAny x} := ⟨.inl (.frac [true, true, true, true, false] [false]), hO⟩
  have img : ∀ z, F z = forwardTrajectory (encAny z.1) := fun z => inv_sound _ _ _ (hF z).1
  have hxy : F x = F y := by rw [img, img]; exact congrArg _ (eE.trans eO.symm)
  have := congrArg Subtype.val (hinj (Subtype.ext hxy))
  cases this
end N07

/-! ## N08. Incoming and delivered widths

Encoding of the §A.3 procedure: the stop test accepts when the incoming width is at most ε;
the enclosure is then rounded outward to multiples of the grid step g. -/

section N08
def floorG (g x : ℚ) : ℚ := g * ⌊x / g⌋
def ceilG (g x : ℚ) : ℚ := g * ⌈x / g⌉
def delivered (g lo hi : ℚ) : ℚ := ceilG g hi - floorG g lo

def N08Bridge : Prop :=
  (∀ lo hi ε g : ℚ, lo ≤ hi → 0 < ε → 0 < g → delivered g lo hi ≤ hi - lo) ∨
  (∀ lo hi ε g : ℚ, lo ≤ hi → 0 < ε → 0 < g → hi - lo ≤ ε → delivered g lo hi ≤ ε)

theorem n08_witness : floorG (1 / 16) (159 / 32) = 79 / 16 ∧ ceilG (1 / 16) (161 / 32) = 81 / 16 := by
  norm_num [floorG, ceilG]

/-- N08 analogy criterion. -/
theorem n08_analogy : ∃ lo hi ε g : ℚ, lo ≤ hi ∧ 0 < ε ∧ 0 < g ∧ hi - lo ≤ ε ∧ ε < delivered g lo hi :=
  ⟨159 / 32, 161 / 32, 1 / 16, 1 / 16, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [delivered, n08_witness.1, n08_witness.2]; norm_num⟩

theorem n08_not_bridge : ¬ N08Bridge := by
  obtain ⟨lo, hi, ε, g, h1, h2, h3, h4, h5⟩ := n08_analogy
  rintro (h | h)
  · exact absurd ((h lo hi ε g h1 h2 h3).trans h4) (not_le.2 h5)
  · exact absurd (h lo hi ε g h1 h2 h3 h4) (not_le.2 h5)
end N08

/-! ## N09. Comparator rails and signed lanes

Encoding. The verdict is ComparatorModel.verdict; lanes are ClassicalShadowsBridge.Lanes.
The inputs considered are all pairs of naturals. -/

section N09
open ComparatorModel (verdict verdict_eq)
open ClassicalShadowsBridge (Lanes)

/-- N09 analogy criterion, first example: the verdict has two values and the lane readout
three, including 0. -/
theorem n09_analogy : (∀ P Q, verdict P Q = true ∨ verdict P Q = false) ∧
    (⟨1, 1⟩ : Lanes).val = 0 ∧ ¬ Function.Injective (fun s : SignType => decide (s ≠ -1)) :=
  ⟨fun P Q => Bool.eq_false_or_eq_true _, by decide, fun h => absurd (@h 0 1 rfl) (by decide)⟩

/-- Swapping the inputs of a tie keeps the verdict, while swapping lanes negates the readout. -/
theorem n09_tie_asymmetry (k : ℕ) (A : Lanes) :
    verdict k k = true ∧ A.swap.val = -A.val ∧ ∀ P Q, P < Q → verdict Q P = !verdict P Q := by
  refine ⟨by simp [verdict_eq], Lanes.val_swap A, fun P Q h => ?_⟩
  simp [verdict_eq, h.le, not_le.2 h]

/-- Strict reading: each verdict is sent to one fixed sign, different for the two verdicts.
No such swap-preserving map exists. -/
theorem n09_not_bridge_strict :
    ¬ ∃ (F : ℕ × ℕ → Lanes) (τ : Bool → SignType), Function.Injective τ ∧
      (∀ x, SignType.sign (F x).val = τ (verdict x.1 x.2)) ∧ ∀ x, F x.swap = (F x).swap := by
  rintro ⟨F, τ, hinj, hτ, hsw⟩
  have zero : (F (0, 0)).val = 0 := by
    have := congrArg Lanes.val (hsw (0, 0))
    rw [Lanes.val_swap] at this
    change (F (0, 0)).val = _ at this
    omega
  have h0 := hτ (0, 0)
  have h1 := hτ (0, 1)
  have h2 := hτ (1, 0)
  have v0 : verdict 0 0 = true := by simp [verdict_eq]
  have v1 : verdict 0 1 = true := by simp [verdict_eq]
  have v2 : verdict 1 0 = false := by simp [verdict_eq]
  simp only [v0, v1, v2] at h0 h1 h2
  rw [zero, sign_zero] at h0
  have e : F (1, 0) = (F (0, 1)).swap := hsw (0, 1)
  rw [← h0] at h1
  rw [e, Lanes.val_swap, sign_eq_zero_iff.1 h1, neg_zero, sign_zero, h0] at h2
  exact absurd (hinj h2) (by decide)

/-- Loose reading: the sign of the readout determines the verdict, with ties sent to 0.
Such a bijective, swap-preserving map exists on all inputs. -/
theorem n09_bridge_loose :
    ∃ (F : ℕ × ℕ → Lanes) (σ : SignType → Bool), Function.Bijective F ∧
      (∀ x, σ (SignType.sign (F x).val) = verdict x.1 x.2) ∧ (∀ x, F x.swap = (F x).swap) ∧
      ∀ x, (F x).val = 0 ↔ x.1 = x.2 := by
  refine ⟨fun x => ⟨x.2, x.1⟩, fun s => decide (s ≠ -1), ⟨?_, fun A => ⟨(A.neg, A.pos), rfl⟩⟩,
    fun x => ?_, fun _ => rfl, fun x => ?_⟩
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h; simpa [and_comm] using h
  · simp [verdict_eq, Lanes.val, sign_eq_neg_one_iff]
  · simp [Lanes.val]; omega
end N09

end Prereg001Other
