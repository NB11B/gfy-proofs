import FanForestKnowsAt
import ReadoutHistory
import ShortestRoute
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bridge: shadow-operator readouts and classical shadows

Connects the readouts of N. J. Bocker, "An Ontology of Math from First Principles"
(rev. 04, §01, §02, §05, §A.1, §A.3) and gfy-proofs' wire readouts to the single-qubit
Pauli classical-shadow estimator of Huang, Kueng and Preskill (arXiv:2002.08953).
Lean 4.34.1, Mathlib d13f23b.

## Status
This is a created bridge. The paper contains no probability, measurement or quantum
mechanics, and its "shadow operators" are not classical shadows. What is proved here:
1. the single-qubit Pauli shadow estimator is unbiased, with variance 3 − ⟨σ⟩²;
2. the paper's §01 obstruction (a colliding readout has no single-valued inverse) holds
   for one snapshot, but not for the distribution of snapshots;
3. for a deterministic readout, having an unbiased estimator is the same as factoring
   through the readout;
4. a finite data-processing inequality on gln's entropy;
5. the empirical Pauli estimate is the paper's signed-lane readout |P| − |N| over a
   denominator, scaled by 3;
6. the 3^k second moment for k-local Pauli strings, in an outcome-space model;
7. a narrow link to the C_sign law in NGC-Quantum-CUDA's SignedCancel.lean.

## Modeling choices of this bridge (not in the paper or in HKP)
* Records are (axis, outcome) pairs; the axis is uniform over X, Y, Z. This is the
  standard reduction of HKP's random single-qubit Cliffords.
* Algebraic identities hold for every trace-one matrix. Real probabilities are proved
  for Bloch vectors in the unit ball; equivalence with positive semidefiniteness is
  not proved.
* Attaching distributions, random views and estimators to gfy's histories is our choice.
* The six-eigenstate model with a hidden coin is a classical simulation of those six
  states only.
* The n-qubit section works with conditional parity expectations and assumes they do
  not depend on the bases chosen outside the support. It has no n-qubit matrices.
* Tallying outcomes into signed lanes is our construction. The general statement uses
  ShortestRoute's count semantics; the live forest appears only in a fixture.
* Reading NGC's leakage as outcome-flip noise is our interpretation.
* Not formalized: global Clifford shadows, the full median-of-means sample complexity,
  and Aaronson's shadow tomography protocol.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

namespace ClassicalShadowsBridge
open Matrix Finset
open scoped BigOperators

/-! ## 1. The single-qubit Pauli shadow -/

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
/-- The three Pauli axes: 0 = X, 1 = Y, 2 = Z. -/
abbrev Axis := Fin 3
/-- One stored measurement record: the chosen axis and the outcome (true = +1, false = −1). -/
abbrev Rec := Axis × Bool

def pauli (a : Axis) : M2 := Matrix.of fun i j =>
  if a = 0 then (if i = j then 0 else 1)
  else if a = 1 then (if i = j then 0 else if i = 0 then -Complex.I else Complex.I)
  else (if i = j then (if i = 0 then 1 else -1) else 0)

def sgn (b : Bool) : ℂ := if b then 1 else -1

/-- The projector onto the eigenstate of axis r.1 with outcome r.2: HKP's U†|b⟩⟨b|U. -/
noncomputable def proj (r : Rec) : M2 := (1 / 2 : ℂ) • (1 + sgn r.2 • pauli r.1)

/-- Joint weight of a record: uniform axis choice times the Born weight tr(P ρ). -/
noncomputable def wt (ρ : M2) (r : Rec) : ℂ := (1 / 3 : ℂ) * (proj r * ρ).trace

/-- Expectation over records. -/
noncomputable def cexp {E : Type} [AddCommMonoid E] [Module ℂ E] (ρ : M2) (f : Rec → E) : E :=
  ∑ r, wt ρ r • f r

/-- The measurement channel M(ρ) = E[U†|b⟩⟨b|U]. -/
noncomputable def chan (ρ : M2) : M2 := cexp ρ proj

/-- Its inverse M⁻¹(A) = 3A − tr(A)·I. -/
def invChan (A : M2) : M2 := (3 : ℂ) • A - A.trace • (1 : M2)

/-- The classical snapshot ρ̂ = 3U†|b⟩⟨b|U − I. -/
noncomputable def snap (r : Rec) : M2 := (3 : ℂ) • proj r - 1

theorem pauli_hermitian (a : Axis) : (pauli a).IsHermitian := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli_orth (a c : Axis) : (pauli a * pauli c).trace = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem proj_trace (r : Rec) : (proj r).trace = 1 := by
  obtain ⟨a, b⟩ := r
  fin_cases a <;> cases b <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem proj_idem (r : Rec) : proj r * proj r = proj r := by
  obtain ⟨a, b⟩ := r
  ext i j
  fin_cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

theorem proj_sum (a : Axis) : proj (a, true) + proj (a, false) = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem proj_diff (a : Axis) : proj (a, true) - proj (a, false) = pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem wt_sum (ρ : M2) : ∑ r, wt ρ r = ρ.trace := by
  simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem wt_axis (ρ : M2) (a : Axis) : wt ρ (a, true) + wt ρ (a, false) = ρ.trace / 3 := by
  rw [wt, wt, ← mul_add, ← trace_add, ← Matrix.add_mul, proj_sum, Matrix.one_mul]; ring

/-- The channel is linear in the state. -/
theorem wt_add (ρ σ : M2) (r : Rec) : wt (ρ + σ) r = wt ρ r + wt σ r := by
  simp only [wt, Matrix.mul_add, trace_add]; ring

theorem wt_smul (c : ℂ) (ρ : M2) (r : Rec) : wt (c • ρ) r = c * wt ρ r := by
  simp only [wt, Matrix.mul_smul, trace_smul, smul_eq_mul]; ring

/-- The Pauli measurement channel is depolarizing with factor 1/3. -/
theorem chan_eq (ρ : M2) : chan ρ = (1 / 3 : ℂ) • (ρ + ρ.trace • (1 : M2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

theorem invChan_chan (ρ : M2) : invChan (chan ρ) = ρ := by
  rw [chan_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem snap_eq_invChan (r : Rec) : snap r = invChan (proj r) := by
  rw [invChan, proj_trace, one_smul, snap]

/-- Main estimator theorem: E[ρ̂] = ρ. -/
theorem unbiased {ρ : M2} (h : ρ.trace = 1) : cexp ρ snap = ρ := by
  rw [Matrix.trace_fin_two] at h
  have h1 : ρ 1 1 = 1 - ρ 0 0 := by linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> simp only [h1] <;> ring_nf <;> simp <;> ring

/-- Every linear observable is estimated without bias from the same records. -/
theorem observable_unbiased {ρ : M2} (h : ρ.trace = 1) (O : M2) :
    ∑ r, wt ρ r * (O * snap r).trace = (O * ρ).trace := by
  conv_rhs => rw [← unbiased h]
  simp only [cexp, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]

/-- A single snapshot is not a state: it acts as −1 on the opposite eigenstate. -/
theorem snap_neg_eigen (a : Axis) (b : Bool) : snap (a, b) * proj (a, !b) = -proj (a, !b) := by
  ext i j
  fin_cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

/-- The integer-valued per-record estimator of ⟨σ_a⟩. -/
def est (a : Axis) (r : Rec) : ℤ := if r.1 = a then (if r.2 then 3 else -3) else 0

theorem trace_pauli_snap (a : Axis) (r : Rec) : (pauli a * snap r).trace = est a r := by
  obtain ⟨c, b⟩ := r
  fin_cases a <;> fin_cases c <;> cases b <;> simp only [est] <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

theorem est_unbiased {ρ : M2} (h : ρ.trace = 1) (a : Axis) :
    ∑ r, wt ρ r * (est a r : ℂ) = (pauli a * ρ).trace := by
  simpa only [trace_pauli_snap] using observable_unbiased h (pauli a)

/-! ### Real probabilities on the Bloch ball -/

/-- ρ(v) = (I + v·σ)/2. -/
noncomputable def bloch (v : Axis → ℝ) : M2 :=
  (1 / 2 : ℂ) • (1 + ∑ a, (v a : ℂ) • pauli a)

def InBall (v : Axis → ℝ) : Prop := ∑ a, v a ^ 2 ≤ 1

def rsgn (b : Bool) : ℝ := if b then 1 else -1

/-- Real probability of a record under Bloch vector v. -/
noncomputable def prob (v : Axis → ℝ) (r : Rec) : ℝ := (1 + rsgn r.2 * v r.1) / 6

theorem bloch_trace (v : Axis → ℝ) : (bloch v).trace = 1 := by
  simp only [bloch]; simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem bloch_pauli (v : Axis → ℝ) (a : Axis) : (pauli a * bloch v).trace = v a := by
  fin_cases a <;> simp only [bloch] <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

theorem wt_bloch (v : Axis → ℝ) (r : Rec) : wt (bloch v) r = prob v r := by
  obtain ⟨a, b⟩ := r
  fin_cases a <;> cases b <;> simp only [bloch, prob, rsgn] <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring_nf <;> simp <;> ring

/-- Every Hermitian trace-one matrix is a Bloch matrix. -/
theorem exists_bloch {ρ : M2} (hH : ρ.IsHermitian) (h : ρ.trace = 1) : ∃ v, bloch v = ρ := by
  rw [Matrix.trace_fin_two] at h
  have h00 : (ρ 0 0).im = 0 := by
    have := congrArg Complex.im (hH.apply 0 0)
    simp at this; linarith
  have h10 : ρ 1 0 = star (ρ 0 1) := (hH.apply 1 0).symm
  have h1 : ρ 1 1 = 1 - ρ 0 0 := by linear_combination h
  refine ⟨![2 * (ρ 0 1).re, -2 * (ρ 0 1).im, 2 * (ρ 0 0).re - 1], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [bloch] <;> simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp [h10, h1, h00] <;> ring

theorem abs_le_one_of_inBall {v : Axis → ℝ} (hv : InBall v) (a : Axis) : |v a| ≤ 1 := by
  have : v a ^ 2 ≤ ∑ c, v c ^ 2 := single_le_sum (fun c _ => sq_nonneg (v c)) (mem_univ a)
  exact abs_le_one_iff_mul_self_le_one.2 (by unfold InBall at hv; nlinarith)

theorem prob_nonneg {v : Axis → ℝ} (hv : InBall v) (r : Rec) : 0 ≤ prob v r := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_le_one_of_inBall hv r.1)
  unfold prob rsgn; split_ifs <;> linarith

theorem prob_sum (v : Axis → ℝ) : ∑ r, prob v r = 1 := by
  simp [prob, rsgn, Fintype.sum_prod_type, Fin.sum_univ_three]; ring

/-! ## 2. Finite channels, shared by both sides -/

section Channels
variable {H O : Type} [Fintype O]

/-- A finite channel: for each hidden input, a weight on each output. -/
abbrev Chan (H O : Type) := H → O → ℝ

def mean (d e : O → ℝ) : ℝ := ∑ o, d o * e o

def variance (d e : O → ℝ) : ℝ := mean d fun o => (e o - mean d e) ^ 2

/-- e estimates g without bias on every hidden input. -/
def Unbiased (K : Chan H O) (g : H → ℝ) (e : O → ℝ) : Prop := ∀ h, mean (K h) e = g h

theorem variance_eq {d : O → ℝ} (hd : ∑ o, d o = 1) (e : O → ℝ) :
    variance d e = mean d (fun o => e o ^ 2) - mean d e ^ 2 := by
  unfold variance
  generalize hm : mean d e = m
  have : ∀ o, d o * (e o - m) ^ 2 = d o * e o ^ 2 - 2 * m * (d o * e o) + m ^ 2 * d o :=
    fun o => by ring
  simp only [mean, this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hd]
  rw [mean] at hm
  rw [hm]; ring

/-- The output law of a mixture of inputs. -/
def mix [Fintype H] (K : Chan H O) (μ : H → ℝ) : O → ℝ := fun o => ∑ h, μ h * K h o

theorem mean_mix [Fintype H] (K : Chan H O) (μ : H → ℝ) (e : O → ℝ) :
    mean (mix K μ) e = mean μ fun h => mean (K h) e := by
  simp only [mean, mix, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun h _ => sum_congr rfl fun o _ => by ring

/-- An estimator unbiased on inputs is unbiased on every mixture of inputs. -/
theorem Unbiased.mix [Fintype H] {K : Chan H O} {g : H → ℝ} {e : O → ℝ} (he : Unbiased K g e) (μ : H → ℝ) :
    mean (mix K μ) e = mean μ g := by
  rw [mean_mix]; congr 1; funext h; exact he h

/-- Only quantities that factor through the output law can be estimated without bias. -/
theorem factorsThrough_of_unbiased {K : Chan H O} {g : H → ℝ} {e : O → ℝ}
    (he : Unbiased K g e) : g.FactorsThrough K := fun u v huv => by
  rw [← he u, ← he v, huv]

theorem not_estimable {K : Chan H O} {g : H → ℝ} {u v : H} (hK : K u = K v) (hg : g u ≠ g v) :
    ¬ ∃ e, Unbiased K g e := fun ⟨_, he⟩ => hg (factorsThrough_of_unbiased he hK)

/-- A deterministic readout, seen as a channel. -/
def detChan [DecidableEq O] (q : H → O) : Chan H O := fun h o => if q h = o then 1 else 0

theorem mean_detChan [DecidableEq O] (q : H → O) (h : H) (e : O → ℝ) :
    mean (detChan q h) e = e (q h) := by
  simp [mean, detChan]

/-- For a deterministic readout, estimability is exactly the factoring relation of the
earlier bridges. -/
theorem estimable_iff_factorsThrough [DecidableEq O] (q : H → O) (g : H → ℝ) :
    (∃ e, Unbiased (detChan q) g e) ↔ g.FactorsThrough q := by
  constructor
  · rintro ⟨e, he⟩ u v huv
    rw [← he u, ← he v, mean_detChan, mean_detChan, huv]
  · intro hg
    classical
    refine ⟨fun o => if ho : ∃ h, q h = o then g ho.choose else 0, fun h => ?_⟩
    rw [mean_detChan]
    have ho : ∃ h', q h' = q h := ⟨h, rfl⟩
    simp only [dite_eq_left ho]
    exact hg ho.choose_spec

/-- The same criterion in gln's vocabulary. -/
theorem estimable_iff_seenBy [Fintype H] [DecidableEq O] (q : H → O) (g : H → ℝ) :
    (∃ e, Unbiased (detChan q) g e) ↔ FanForestKnowsAt.SeenBy q g :=
  (estimable_iff_factorsThrough q g).trans FanForestKnowsAt.seenBy_iff.symm

end Channels

/-- §01: "if distinct inputs u, v have the same readout q, then a single-valued inverse
at q cannot return both." -/
theorem no_single_valued_inverse {H O : Type} (q : H → O) {u v : H} (hq : q u = q v)
    (hne : u ≠ v) : ¬ ∃ inv : O → H, inv (q u) = u ∧ inv (q v) = v :=
  fun ⟨_, hu, hv⟩ => hne (by rw [← hu, ← hv, hq])

/-! ### The Pauli channel in this language -/

noncomputable def rest (a : Axis) (r : Rec) : ℝ := est a r

theorem rest_eq (a : Axis) (r : Rec) :
    rest a r = if r.1 = a then 3 * rsgn r.2 else 0 := by
  unfold rest est rsgn; split_ifs <;> norm_num

theorem mean_rest (v : Axis → ℝ) (a : Axis) : mean (prob v) (rest a) = v a := by
  fin_cases a <;> simp [mean, rest_eq, prob, rsgn, Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring

theorem second_moment_rest (v : Axis → ℝ) (a : Axis) :
    mean (prob v) (fun r => rest a r ^ 2) = 3 := by
  fin_cases a <;> simp [mean, rest_eq, prob, rsgn, Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring

theorem variance_rest (v : Axis → ℝ) (a : Axis) : variance (prob v) (rest a) = 3 - v a ^ 2 := by
  rw [variance_eq (prob_sum v), second_moment_rest, mean_rest]

/-- The k = 1 case of HKP's 3^k bound. -/
theorem variance_rest_le (v : Axis → ℝ) (a : Axis) : variance (prob v) (rest a) ≤ 3 := by
  rw [variance_rest]; nlinarith [sq_nonneg (v a)]

/-- One set of records estimates all three Pauli observables. -/
theorem pauli_unbiased_all (a : Axis) :
    Unbiased (fun v : {v : Axis → ℝ // InBall v} => prob v.1) (fun v => v.1 a) (rest a) :=
  fun v => mean_rest v.1 a

/-- At the level of distributions the state is recoverable. -/
theorem wt_injective {ρ σ : M2} (hρ : ρ.trace = 1) (hσ : σ.trace = 1) (h : wt ρ = wt σ) :
    ρ = σ := by
  rw [← unbiased hρ, ← unbiased hσ]; simp only [cexp, h]

theorem prob_injective : Function.Injective prob := fun v w h => by
  funext a; rw [← mean_rest v a, ← mean_rest w a, h]

/-- Bloch vector of the eigenstate r. -/
def eig (r : Rec) : Axis → ℝ := fun a => if a = r.1 then rsgn r.2 else 0

theorem bloch_eig (r : Rec) : bloch (eig r) = proj r := by
  obtain ⟨a, b⟩ := r
  ext i j
  fin_cases a <;> cases b <;> fin_cases i <;> fin_cases j <;> simp only [bloch, eig, rsgn] <;>
    simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

theorem eig_inBall (r : Rec) : InBall (eig r) := by
  obtain ⟨a, b⟩ := r
  cases b <;> simp [InBall, eig, rsgn]

/-- The output law of the six eigenstates determines the eigenstate, in gln's KnowsAt. -/
theorem law_knows_state : FanForestKnowsAt.SeenBy (fun r : Rec => prob (eig r)) (id : Rec → Rec) :=
  FanForestKnowsAt.seenBy_iff.2 fun r s h => by
    have key := congrFun (prob_injective h) r.1
    obtain ⟨a, b⟩ := r; obtain ⟨c, d⟩ := s
    by_cases hac : a = c
    · subst hac
      cases b <;> cases d <;> first | rfl | norm_num [eig, rsgn] at key
    · cases b <;> norm_num [eig, rsgn, hac] at key

/-- But one record does not determine the state. No decoder from a single record is right on every possible record of every state. -/
theorem no_single_record_decoder :
    ¬ ∃ dec : Rec → Rec, ∀ s r, 0 < prob (eig s) r → dec r = s :=
  fun ⟨dec, h⟩ => absurd ((h (0, true) (0, true) (by norm_num [prob, eig, rsgn])).symm.trans
    (h (2, true) (0, true) (by norm_num [prob, eig, rsgn]))) (by decide)

/-- A fixed-basis measurement: always measure along axis c. -/
noncomputable def fixedChan (c : Axis) (v : Axis → ℝ) : Bool → ℝ :=
  fun b => (1 + rsgn b * v c) / 2

/-- Without randomizing the basis, the other components cannot be estimated. -/
theorem fixed_not_estimable {a c : Axis} (hac : a ≠ c) :
    ¬ ∃ e, Unbiased (fun v : {v : Axis → ℝ // InBall v} => fixedChan c v.1) (fun v => v.1 a) e :=
  not_estimable (u := ⟨eig (a, true), eig_inBall _⟩) (v := ⟨eig (a, false), eig_inBall _⟩)
    (by funext b; simp [fixedChan, eig, hac.symm]) (by norm_num [eig, rsgn])

/-! ### A randomized readout of gfy histories (created analogue) -/

/-- Choose one of three views uniformly; report the view and the value read there. -/
noncomputable def viewChan {H : Type} (val : Fin 3 → H → Bool) : Chan H Rec :=
  fun h r => if val r.1 h = r.2 then 1 / 3 else 0

/-- The very same estimator recovers each view's ±1 value. -/
theorem viewChan_unbiased {H : Type} (val : Fin 3 → H → Bool) (a : Fin 3) :
    Unbiased (viewChan val) (fun h => rsgn (val a h)) (rest a) := fun h => by
  have : ∀ r, viewChan val h r * rest a r =
      if r = (a, val a h) then rsgn (val a h) else 0 := by
    rintro ⟨c, b⟩
    by_cases hc : c = a
    · subst hc; cases hv : val c h <;> cases b <;> simp [viewChan, rest_eq, rsgn, hv] <;> norm_num
    · simp [viewChan, rest_eq, hc]
  simp [mean, this]

open ReadoutHistoryBridge in
/-- Three Boolean views of a gfy wire history. -/
def gfyViews : Fin 3 → History → Bool
  | 0 => ratioReadout
  | 1 => fun w => decide (ternaryOwnerOfWire w ≠ .none)
  | 2 => fun w => decide (0 < (countVec w).d)

open ReadoutHistoryBridge in
theorem gfy_views_unbiased (a : Fin 3) :
    Unbiased (viewChan gfyViews) (fun w => rsgn (gfyViews a w)) (rest a) :=
  viewChan_unbiased gfyViews a

/-- The same criterion without finiteness: an exact decoder on the readout exists iff
g factors through it. -/
theorem decodable_iff_factorsThrough {H O : Type} (q : H → O) (g : H → ℝ) :
    (∃ e : O → ℝ, ∀ h, e (q h) = g h) ↔ g.FactorsThrough q := by
  constructor
  · rintro ⟨e, he⟩ u v huv
    rw [← he u, ← he v, huv]
  · intro hg
    classical
    refine ⟨fun o => if ho : ∃ h, q h = o then g ho.choose else 0, fun h => ?_⟩
    have ho : ∃ h', q h' = q h := ⟨h, rfl⟩
    simp only [dite_eq_left ho]
    exact hg ho.choose_spec

open ReadoutHistoryBridge in
/-- Whether a history starts with D, as a number. -/
def startsD (w : History) : ℝ := if w.head? = some .D then 1 else 0

open ReadoutHistoryBridge in
/-- An order-sensitive fact cannot be read off gfy's count readout. -/
theorem countVec_not_decodable : ¬ ∃ e : Vec4 → ℝ, ∀ w, e (countVec w) = startsD w := by
  rw [decodable_iff_factorsThrough]
  intro h
  have := @h wLeft wRight (by decide)
  simp [startsD, wLeft, wRight] at this

open ReadoutHistoryBridge in
/-- Every numeric fact about a history can be read off its trajectory. -/
theorem trajectory_decodable (g : History → ℝ) :
    ∃ e : List BaryPoint → ℝ, ∀ w, e (forwardTrajectory w) = g w :=
  (decodable_iff_factorsThrough _ g).2 (readout_factorsThrough_trajectory g)

/-! ## 3. Information in a randomized readout -/

section Info
open ReadoutHistoryBridge (finset_entropy_le_of_factorsThrough finset_entropy_eq_of_mutual
  finset_entropy_lt_of_collision condEntropy_nonneg)
variable {Ω α β γ : Type} {S : Finset Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

/-- Mutual information in nats, built from gln's finite entropy. -/
noncomputable def mutualInfo (S : Finset Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  S.entropy X + S.entropy Y - S.entropy fun ω => (X ω, Y ω)

theorem mutualInfo_nonneg (hs : S.Nonempty) : 0 ≤ mutualInfo S X Y :=
  sub_nonneg.2 (entropy_prod_le hs)

theorem mutualInfo_le_left : mutualInfo S X Y ≤ S.entropy X := by
  have := finset_entropy_le_of_factorsThrough (S := S) (X := fun ω => (X ω, Y ω)) (Y := Y)
    fun _ _ h => congrArg Prod.snd h
  unfold mutualInfo; linarith

theorem mutualInfo_le_right : mutualInfo S X Y ≤ S.entropy Y := by
  have := finset_entropy_le_of_factorsThrough (S := S) (X := fun ω => (X ω, Y ω)) (Y := X)
    fun _ _ h => congrArg Prod.fst h
  unfold mutualInfo; linarith

/-- Data processing: post-processing an observation cannot add information about X. -/
theorem mutualInfo_le_of_factorsThrough (h : Z.FactorsThrough Y) :
    mutualInfo S X Z ≤ mutualInfo S X Y := by
  have key := entropy_prod_add_le (s := S) (X := fun ω => (X ω, Z ω)) (Y := Y) (Z := Z)
    (fun _ _ e => congrArg Prod.snd e) h
  have eq : S.entropy (fun ω => ((X ω, Z ω), Y ω)) = S.entropy fun ω => (X ω, Y ω) :=
    finset_entropy_eq_of_mutual
      (fun u v e => by
        simp only [Prod.mk.injEq] at e ⊢
        exact ⟨⟨e.1, h e.2⟩, e.2⟩)
      (fun u v e => by
        simp only [Prod.mk.injEq] at e ⊢
        exact ⟨e.1.1, e.2⟩)
  rw [eq] at key
  unfold mutualInfo; linarith

theorem mutualInfo_comp_le (f : β → γ) : mutualInfo S X (fun ω => f (Y ω)) ≤ mutualInfo S X Y :=
  mutualInfo_le_of_factorsThrough fun _ _ e => congrArg f e

/-- If the observation determines X, it carries all of X's entropy. -/
theorem mutualInfo_eq_of_factorsThrough (h : X.FactorsThrough Y) :
    mutualInfo S X Y = S.entropy X := by
  have : S.entropy (fun ω => (X ω, Y ω)) = S.entropy Y :=
    finset_entropy_eq_of_mutual
      (fun u v e => by
        have e' : Y u = Y v := e
        exact Prod.ext (h e') e')
      (fun u v e => (Prod.mk.inj e).2)
  unfold mutualInfo; rw [this]; ring

/-- A randomized measurement is a deterministic readout of (input, seed). -/
def seeded {H C O : Type} (m : H → C → O) (ω : H × C) : O := m ω.1 ω.2

theorem seeded_entropy_le {H C O : Type} (S : Finset (H × C)) (m : H → C → O) :
    S.entropy (seeded m) ≤ S.entropy (id : H × C → H × C) :=
  finset_entropy_le_of_factorsThrough fun _ _ e => congrArg (seeded m) e

end Info

/-- A trial in the six-eigenstate model: hidden state, chosen axis, hidden coin. -/
abbrev Trial := Rec × Axis × Bool

/-- The outcome equals the state's sign when the axes agree and is a fair coin otherwise. -/
def observe (s : Rec) (c : Axis × Bool) : Rec := (c.1, if s.1 = c.1 then s.2 else c.2)

def hits (s r : Rec) : ℕ := (univ.filter fun c : Axis × Bool => observe s c = r).card

/-- The classical model reproduces the Born weights of the six eigenstates exactly. -/
theorem hits_eq_wt (s r : Rec) : wt (proj s) r = (hits s r : ℂ) / 6 := by
  rw [← bloch_eig, wt_bloch]
  have : prob (eig s) r = (hits s r : ℝ) / 6 := by
    obtain ⟨a, b⟩ := s; obtain ⟨c, d⟩ := r
    by_cases hac : c = a
    · subst hac
      have : hits (c, b) (c, d) = if b = d then 2 else 0 := by
        unfold hits
        have hf : (univ.filter fun x : Axis × Bool => observe (c, b) x = (c, d)) =
            if b = d then {(c, true), (c, false)} else ∅ := by
          ext ⟨x, y⟩
          by_cases hx : c = x
          · subst hx; cases b <;> cases d <;> cases y <;> simp [observe]
          · have hx' : x ≠ c := Ne.symm hx
            split_ifs <;> simp [observe, hx, hx']
        rw [hf]; split_ifs <;> simp
      rw [this]; cases b <;> cases d <;> norm_num [prob, eig, rsgn]
    · have : hits (a, b) (c, d) = 1 := by
        unfold hits
        have hf : (univ.filter fun x : Axis × Bool => observe (a, b) x = (c, d)) = {(c, d)} := by
          ext ⟨x, y⟩
          by_cases hx : x = c
          · subst hx; simp [observe, Ne.symm hac]
          · simp [observe, hx]
        rw [hf]; rfl
      rw [this]; simp [prob, eig, hac]
  rw [this]; push_cast; rfl

/-- One record does not determine the hidden state. -/
theorem observe_not_knows_state :
    ¬ FanForestKnowsAt.SeenBy (seeded observe) (Prod.fst : Trial → Rec) :=
  FanForestKnowsAt.not_seenBy ((0, true), 0, true) ((2, true), 0, true) (by decide) (by decide)

/-- Strictly less than full information about the state in one record. -/
theorem observe_info_lt :
    mutualInfo univ (Prod.fst : Trial → Rec) (seeded observe) <
      (univ : Finset Trial).entropy Prod.fst := by
  have := ReadoutHistoryBridge.finset_entropy_lt_of_collision (S := (univ : Finset Trial))
    (X := fun ω : Trial => (ω.1, seeded observe ω)) (Y := seeded observe)
    (u := ((0, true), 0, true)) (v := ((2, true), 0, true))
    (fun _ _ e => congrArg Prod.snd e) (mem_univ _) (mem_univ _) (by decide) (by decide)
  unfold mutualInfo; linarith

/-- The per-record estimate carries no more information than the record. -/
theorem est_info_le (a : Axis) :
    mutualInfo univ (Prod.fst : Trial → Rec) (fun ω => est a (seeded observe ω)) ≤
      mutualInfo univ (Prod.fst : Trial → Rec) (seeded observe) :=
  mutualInfo_comp_le (est a)

/-- gfy's three witness histories, indexed. -/
def gfyHist : Fin 3 → ReadoutHistoryBridge.History
  | 0 => ReadoutHistoryBridge.wLeft
  | 1 => ReadoutHistoryBridge.wRight
  | 2 => ReadoutHistoryBridge.wTern

def gfyObserve (i c : Fin 3) : Rec := (c, gfyViews c (gfyHist i))

/-- The same strict loss for one randomized view of gfy's histories. -/
theorem gfy_view_info_lt :
    mutualInfo univ (Prod.fst : Fin 3 × Fin 3 → Fin 3) (seeded gfyObserve) <
      (univ : Finset (Fin 3 × Fin 3)).entropy Prod.fst := by
  have := ReadoutHistoryBridge.finset_entropy_lt_of_collision
    (S := (univ : Finset (Fin 3 × Fin 3)))
    (X := fun ω : Fin 3 × Fin 3 => (ω.1, seeded gfyObserve ω)) (Y := seeded gfyObserve)
    (u := (1, 0)) (v := (2, 0))
    (fun _ _ e => congrArg Prod.snd e) (mem_univ _) (mem_univ _) (by decide) (by decide)
  unfold mutualInfo; linarith

/-! ## 4. The estimate as a signed-lane readout (§02, §05) -/

/-- Two sign lanes (P, N), as in §05. -/
structure Lanes where
  pos : ℕ
  neg : ℕ
  deriving DecidableEq, Repr

namespace Lanes
/-- §02: |P| − |N|. -/
def val (A : Lanes) : ℤ := (A.pos : ℤ) - A.neg
/-- §05: −A = (N, P). -/
def swap (A : Lanes) : Lanes := ⟨A.neg, A.pos⟩
/-- §05: A ⊕ C. -/
def add (A C : Lanes) : Lanes := ⟨A.pos + C.pos, A.neg + C.neg⟩
/-- §05: the signed product. -/
def mul (A C : Lanes) : Lanes :=
  ⟨A.pos * C.pos + A.neg * C.neg, A.pos * C.neg + A.neg * C.pos⟩

theorem val_swap (A : Lanes) : A.swap.val = -A.val := by simp [swap, val]
theorem val_add (A C : Lanes) : (A.add C).val = A.val + C.val := by simp [add, val]; ring
theorem val_mul (A C : Lanes) : (A.mul C).val = A.val * C.val := by simp [mul, val]; ring
end Lanes

/-- Put each matching outcome in the lane of its sign. -/
def lane (a : Axis) (r : Rec) : Lanes :=
  if r.1 = a then (if r.2 then ⟨1, 0⟩ else ⟨0, 1⟩) else ⟨0, 0⟩

def tally (a : Axis) : List Rec → Lanes
  | [] => ⟨0, 0⟩
  | r :: rs => (lane a r).add (tally a rs)

theorem lane_val (a : Axis) (r : Rec) : est a r = 3 * (lane a r).val := by
  unfold est lane; split_ifs <;> rfl

theorem tally_val (a : Axis) (rs : List Rec) :
    (rs.map (est a)).sum = 3 * (tally a rs).val := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons, List.sum_cons, ih, tally, Lanes.val_add, lane_val]; ring

/-- The empirical estimate, as the ordered ratio [3(|P| − |N|), N]. -/
def laneEstimate (a : Axis) (rs : List Rec) : ℚ := (3 * (tally a rs).val : ℤ) / (rs.length : ℚ)

theorem laneEstimate_eq_mean (a : Axis) (rs : List Rec) :
    laneEstimate a rs = ((rs.map (est a)).sum : ℚ) / rs.length := by
  rw [laneEstimate, tally_val]

/-- The matrix form of the same average. -/
theorem tally_eq_trace (a : Axis) (rs : List Rec) :
    (pauli a * (rs.map snap).sum).trace = 3 * ((tally a rs).val : ℂ) := by
  induction rs with
  | nil => simp [tally, Lanes.val]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, Matrix.mul_add, trace_add, ih, trace_pauli_snap, tally,
      Lanes.val_add, lane_val]
    push_cast; ring

/-- Flipping every outcome is §05's negation by lane swap. -/
theorem tally_flip (a : Axis) (rs : List Rec) :
    tally a (rs.map fun r => (r.1, !r.2)) = (tally a rs).swap := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, tally, ih, lane, Lanes.add, Lanes.swap]
    split_ifs <;> simp_all

theorem nD_rep (n : ℕ) : ShortestRouteBridge.nD (List.replicate n .D) = n := by
  induction n <;> simp_all [List.replicate_succ, ShortestRouteBridge.nD]

theorem nT_rep (n : ℕ) : ShortestRouteBridge.nT (List.replicate n .D) = 0 := by
  induction n <;> simp_all [List.replicate_succ, ShortestRouteBridge.nT]

/-- In ShortestRoute's count semantics: one D per matching outcome on its port. -/
theorem tally_eq_gain (a : Axis) (rs : List Rec) :
    (ShortestRouteBridge.leaves (List.replicate (tally a rs).pos .D) : ℤ) -
      ShortestRouteBridge.leaves (List.replicate (tally a rs).neg .D) = (tally a rs).val := by
  simp [ShortestRouteBridge.leaves, ShortestRouteBridge.run, ShortestRouteBridge.gain_eq,
    Lanes.val, nD_rep, nT_rep]

/-- Two-qubit parity on one joint record is the signed product of the two lanes. -/
theorem parity_eq_mul (a c : Axis) (r s : Rec) :
    est a r * est c s = 9 * ((lane a r).mul (lane c s)).val := by
  rw [Lanes.val_mul, lane_val, lane_val]; ring

/-- For independent records on two qubits, the product of the tallies is the sum of the
pairwise parity estimates. -/
theorem tally_mul_eq (a c : Axis) (rs ss : List Rec) :
    (rs.map fun r => (ss.map fun s => est a r * est c s).sum).sum =
      9 * ((tally a rs).mul (tally c ss)).val := by
  have inner : ∀ r, (ss.map fun s => est a r * est c s).sum = est a r * (3 * (tally c ss).val) := by
    intro r; rw [← tally_val, List.sum_map_mul_left]
  simp only [inner]
  rw [List.sum_map_mul_right, tally_val, Lanes.val_mul]; ring

/-- A live fixture: ports 0 and 1, one D per matching outcome, read with §02's readout. -/
def fixtureRecs : List Rec := [(2, true), (0, false), (2, true), (2, false), (1, true), (2, true)]

open FanForestKnowsAt in
theorem fixture_live_tally :
    tally 2 fixtureRecs = ⟨3, 1⟩ ∧
    legal (seeds 2) [D_ 0, D_ 2, D_ 1, D_ 4] = true ∧
    signed (exec (seeds 2) [D_ 0, D_ 2, D_ 1, D_ 4]) 0 1 = (tally 2 fixtureRecs).val ∧
    (fixtureRecs.map (est 2)).sum = 6 := by decide

theorem tally_perm (a : Axis) {rs ss : List Rec} (h : rs.Perm ss) : tally a rs = tally a ss := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp only [tally, ih]
  | swap r s _ => simp only [tally, Lanes.add, Lanes.mk.injEq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Like gfy's count vector, the tally forgets order. -/
theorem tally_entropy_lt (a : Axis) :
    ({[(a, true), (a, false)], [(a, false), (a, true)]} : Finset (List Rec)).entropy (tally a) <
      ({[(a, true), (a, false)], [(a, false), (a, true)]} : Finset (List Rec)).entropy id :=
  ReadoutHistoryBridge.finset_entropy_lt_of_collision (u := [(a, true), (a, false)])
    (v := [(a, false), (a, true)]) (fun _ _ e => congrArg (tally a) e) (by simp) (by simp)
    (tally_perm a (List.Perm.swap _ _ _)) (by simp)

/-- Every snapshot entry is a Gaussian rational with denominator 2 (§A.3 has
Gaussian-rational fixtures). -/
theorem snap_gaussian (r : Rec) (i j : Fin 2) :
    ∃ x y : ℤ, snap r i j = ((x : ℂ) + y * Complex.I) / 2 := by
  obtain ⟨a, b⟩ := r
  fin_cases a <;> cases b <;> fin_cases i <;> fin_cases j
  · exact ⟨1, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨-3, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨-3, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨1, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨1, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨3, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨3, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨1, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨1, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨0, 3, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨0, -3, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨1, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨1, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨0, -3, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨0, 3, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨1, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨-2, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨0, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨0, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨4, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨4, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨0, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨0, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩
  · exact ⟨-2, 0, by simp [chan, cexp, wt, proj, snap, invChan, sgn, pauli, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring⟩

/-! ## 5. Concentration and the median step -/

/-- Chebyshev's inequality for a finite law. -/
theorem chebyshev {O : Type} [Fintype O] {d : O → ℝ} (hd : ∀ o, 0 ≤ d o) (e : O → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ o, (if ε ≤ |e o - mean d e| then d o else 0) ≤ variance d e / ε ^ 2 := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  refine sum_le_sum fun o _ => ?_
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left ?_ (hd o)
    show ε ^ 2 ≤ (e o - mean d e) ^ 2
    rw [← sq_abs (e o - mean d e)]
    exact pow_le_pow_left₀ hε.le h 2
  · rw [zero_mul]; exact mul_nonneg (hd o) (sq_nonneg _)

/-- The deterministic core of median of means: if fewer than half of the block means miss
by more than ε, any median is within ε. -/
theorem median_within {K : Type} [Fintype K] (x : K → ℝ) (m θ ε : ℝ)
    (hlo : Fintype.card K ≤ 2 * (univ.filter fun k => x k ≤ m).card)
    (hhi : Fintype.card K ≤ 2 * (univ.filter fun k => m ≤ x k).card)
    (hbad : 2 * (univ.filter fun k => ε < |x k - θ|).card < Fintype.card K) :
    |m - θ| ≤ ε := by
  rw [abs_le]
  constructor
  · by_contra hc
    have : (univ.filter fun k => x k ≤ m).card ≤ (univ.filter fun k => ε < |x k - θ|).card :=
      card_le_card fun k hk => by
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        exact lt_abs.2 (Or.inr (by linarith))
    omega
  · by_contra hc
    have : (univ.filter fun k => m ≤ x k).card ≤ (univ.filter fun k => ε < |x k - θ|).card :=
      card_le_card fun k hk => by
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        exact lt_abs.2 (Or.inl (by linarith))
    omega

/-! ## 6. k-local Pauli strings on n qubits (outcome-space model) -/

section Multi
variable {n : ℕ}

/-- Per-site factor of the k-local estimator. -/
def site (S : Finset (Fin n)) (t : Fin n → Axis) (i : Fin n) (c : Axis) : ℝ :=
  if i ∈ S then (if c = t i then 3 else 0) else 1

/-- Weight 3^k when the chosen bases agree with the target on its support, else 0. -/
def scale (S : Finset (Fin n)) (t b : Fin n → Axis) : ℝ := ∏ i, site S t i (b i)

theorem scale_of_agree {S : Finset (Fin n)} {t b : Fin n → Axis} (h : ∀ i ∈ S, b i = t i) :
    scale S t b = 3 ^ S.card := by
  have : ∀ i, site S t i (b i) = if i ∈ S then 3 else 1 := fun i => by
    unfold site; split_ifs with hi hb
    · rfl
    · exact absurd (h i hi) hb
    · rfl
  simp [scale, this]

theorem scale_of_disagree {S : Finset (Fin n)} {t b : Fin n → Axis} {i : Fin n} (hi : i ∈ S)
    (h : b i ≠ t i) : scale S t b = 0 :=
  prod_eq_zero (mem_univ i) (by simp [site, hi, h])

theorem sum_scale (S : Finset (Fin n)) (t : Fin n → Axis) :
    ∑ b, scale S t b = 3 ^ n := by
  unfold scale
  rw [← Fintype.prod_sum]
  have : ∀ i, ∑ c, site S t i c = 3 := fun i => by unfold site; split_ifs <;> simp
  simp [this]

/-- Average over uniformly chosen bases. -/
noncomputable def basisAvg (f : (Fin n → Axis) → ℝ) : ℝ := (∑ b, f b) / 3 ^ n

/-- μ b is the expected parity on S given bases b. If it equals θ whenever the bases agree
on S, the estimator is unbiased. -/
theorem multi_unbiased (S : Finset (Fin n)) (t : Fin n → Axis) (μ : (Fin n → Axis) → ℝ) (θ : ℝ)
    (hμ : ∀ b, (∀ i ∈ S, b i = t i) → μ b = θ) :
    basisAvg (fun b => scale S t b * μ b) = θ := by
  have : ∀ b, scale S t b * μ b = scale S t b * θ := fun b => by
    by_cases h : ∀ i ∈ S, b i = t i
    · rw [hμ b h]
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      simp [scale_of_disagree hi hne]
  simp only [basisAvg, this, ← sum_mul, sum_scale]
  field_simp

/-- With ±1 parities the second moment is exactly 3^k. -/
theorem multi_second_moment (S : Finset (Fin n)) (t : Fin n → Axis) :
    basisAvg (fun b => scale S t b ^ 2) = 3 ^ S.card := by
  have : ∀ b, scale S t b ^ 2 = scale S t b * 3 ^ S.card := fun b => by
    by_cases h : ∀ i ∈ S, b i = t i
    · rw [scale_of_agree h, sq]
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      simp [scale_of_disagree hi hne]
  simp only [basisAvg, this, ← sum_mul, sum_scale]
  field_simp

/-- One qubit: the multi-qubit weight agrees with the single-qubit estimator. -/
theorem scale_one (a : Axis) (r : Rec) :
    scale univ (fun _ : Fin 1 => a) (fun _ => r.1) * rsgn r.2 = rest a r := by
  simp only [scale, site, rest_eq, Fin.prod_univ_one, mem_univ, ite_true]
  split_ifs <;> simp

theorem multi_variance_le (S : Finset (Fin n)) (t : Fin n → Axis) (μ : (Fin n → Axis) → ℝ) :
    basisAvg (fun b => scale S t b ^ 2) - basisAvg (fun b => scale S t b * μ b) ^ 2 ≤
      3 ^ S.card := by
  rw [multi_second_moment]; exact sub_le_self _ (sq_nonneg _)

end Multi

/-! ## 7. Outcome-flip noise and NGC's C_sign law -/

/-- Flip the recorded outcome with probability p. -/
def flipNoise (p : ℝ) (d : Rec → ℝ) : Rec → ℝ := fun r => (1 - p) * d r + p * d (r.1, !r.2)

theorem mean_flipNoise (p : ℝ) (d : Rec → ℝ) (a : Axis) :
    mean (flipNoise p d) (rest a) = (1 - 2 * p) * mean d (rest a) := by
  fin_cases a <;> simp [mean, flipNoise, rest_eq, rsgn, Fintype.sum_prod_type,
    Fin.sum_univ_three] <;> ring

theorem flipNoise_comp (p q : ℝ) (d : Rec → ℝ) :
    flipNoise q (flipNoise p d) = flipNoise (p + q - 2 * p * q) d := by
  funext ⟨a, b⟩; simp only [flipNoise, Bool.not_not]; ring

/-- Copied from NGC-Quantum-CUDA (7e4fdb4) lean/SignedCancel.lean. -/
def leakNum (k : Nat) : Nat := 2 ^ (k + 1) - 1
def leakDen (k : Nat) : Nat := 2 ^ (k + 2)

noncomputable def leak (k : ℕ) : ℝ := (leakNum k : ℝ) / leakDen k

theorem leak_eq (k : ℕ) : leak k = 1 / 2 - 1 / 2 ^ (k + 2) := by
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  simp only [leak, leakNum, leakDen]
  push_cast [Nat.cast_sub this]
  field_simp; ring

/-- NGC's C_sign(k) = 1/2^(k+1) is the attenuation of the shadow estimate under flip noise. -/
theorem csign_attenuation (k : ℕ) (v : Axis → ℝ) (a : Axis) :
    mean (flipNoise (leak k) (prob v)) (rest a) = v a / 2 ^ (k + 1) := by
  rw [mean_flipNoise, mean_rest, leak_eq]; field_simp; ring

/-- NGC's halving step: one more independent 1/4 flip. -/
theorem csign_step (k : ℕ) (d : Rec → ℝ) :
    flipNoise (1 / 4) (flipNoise (leak k) d) = flipNoise (leak (k + 1)) d := by
  rw [flipNoise_comp, leak_eq, leak_eq]; congr 1; ring

/-- Known flip noise can be undone by rescaling; the second moment grows as 4^k. -/
theorem csign_corrected (k : ℕ) (v : Axis → ℝ) (a : Axis) :
    mean (flipNoise (leak k) (prob v)) (fun r => 2 ^ (k + 1) * rest a r) = v a ∧
    mean (flipNoise (leak k) (prob v)) (fun r => (2 ^ (k + 1) * rest a r) ^ 2) =
      3 * 4 ^ (k + 1) := by
  constructor
  · have : mean (flipNoise (leak k) (prob v)) (fun r => 2 ^ (k + 1) * rest a r) =
        2 ^ (k + 1) * mean (flipNoise (leak k) (prob v)) (rest a) := by
      simp only [mean, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, csign_attenuation]; field_simp
  · have h4 : (4 : ℝ) ^ (k + 1) = (2 ^ (k + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    generalize (2 : ℝ) ^ (k + 1) = c
    generalize leak k = p
    fin_cases a <;> simp [mean, flipNoise, prob, rest_eq, rsgn, Fintype.sum_prod_type,
      Fin.sum_univ_three] <;> ring

end ClassicalShadowsBridge

#print axioms ClassicalShadowsBridge.pauli_hermitian
#print axioms ClassicalShadowsBridge.pauli_orth
#print axioms ClassicalShadowsBridge.proj_trace
#print axioms ClassicalShadowsBridge.proj_idem
#print axioms ClassicalShadowsBridge.proj_sum
#print axioms ClassicalShadowsBridge.proj_diff
#print axioms ClassicalShadowsBridge.wt_sum
#print axioms ClassicalShadowsBridge.wt_axis
#print axioms ClassicalShadowsBridge.wt_add
#print axioms ClassicalShadowsBridge.wt_smul
#print axioms ClassicalShadowsBridge.chan_eq
#print axioms ClassicalShadowsBridge.invChan_chan
#print axioms ClassicalShadowsBridge.snap_eq_invChan
#print axioms ClassicalShadowsBridge.unbiased
#print axioms ClassicalShadowsBridge.observable_unbiased
#print axioms ClassicalShadowsBridge.snap_neg_eigen
#print axioms ClassicalShadowsBridge.trace_pauli_snap
#print axioms ClassicalShadowsBridge.est_unbiased
#print axioms ClassicalShadowsBridge.bloch_trace
#print axioms ClassicalShadowsBridge.bloch_pauli
#print axioms ClassicalShadowsBridge.wt_bloch
#print axioms ClassicalShadowsBridge.exists_bloch
#print axioms ClassicalShadowsBridge.abs_le_one_of_inBall
#print axioms ClassicalShadowsBridge.prob_nonneg
#print axioms ClassicalShadowsBridge.prob_sum
#print axioms ClassicalShadowsBridge.variance_eq
#print axioms ClassicalShadowsBridge.mean_mix
#print axioms ClassicalShadowsBridge.Unbiased.mix
#print axioms ClassicalShadowsBridge.factorsThrough_of_unbiased
#print axioms ClassicalShadowsBridge.not_estimable
#print axioms ClassicalShadowsBridge.mean_detChan
#print axioms ClassicalShadowsBridge.estimable_iff_factorsThrough
#print axioms ClassicalShadowsBridge.estimable_iff_seenBy
#print axioms ClassicalShadowsBridge.no_single_valued_inverse
#print axioms ClassicalShadowsBridge.rest_eq
#print axioms ClassicalShadowsBridge.mean_rest
#print axioms ClassicalShadowsBridge.second_moment_rest
#print axioms ClassicalShadowsBridge.variance_rest
#print axioms ClassicalShadowsBridge.variance_rest_le
#print axioms ClassicalShadowsBridge.pauli_unbiased_all
#print axioms ClassicalShadowsBridge.wt_injective
#print axioms ClassicalShadowsBridge.prob_injective
#print axioms ClassicalShadowsBridge.bloch_eig
#print axioms ClassicalShadowsBridge.eig_inBall
#print axioms ClassicalShadowsBridge.law_knows_state
#print axioms ClassicalShadowsBridge.no_single_record_decoder
#print axioms ClassicalShadowsBridge.fixed_not_estimable
#print axioms ClassicalShadowsBridge.viewChan_unbiased
#print axioms ClassicalShadowsBridge.gfy_views_unbiased
#print axioms ClassicalShadowsBridge.decodable_iff_factorsThrough
#print axioms ClassicalShadowsBridge.countVec_not_decodable
#print axioms ClassicalShadowsBridge.trajectory_decodable
#print axioms ClassicalShadowsBridge.mutualInfo_nonneg
#print axioms ClassicalShadowsBridge.mutualInfo_le_left
#print axioms ClassicalShadowsBridge.mutualInfo_le_right
#print axioms ClassicalShadowsBridge.mutualInfo_le_of_factorsThrough
#print axioms ClassicalShadowsBridge.mutualInfo_comp_le
#print axioms ClassicalShadowsBridge.mutualInfo_eq_of_factorsThrough
#print axioms ClassicalShadowsBridge.seeded_entropy_le
#print axioms ClassicalShadowsBridge.hits_eq_wt
#print axioms ClassicalShadowsBridge.observe_not_knows_state
#print axioms ClassicalShadowsBridge.observe_info_lt
#print axioms ClassicalShadowsBridge.est_info_le
#print axioms ClassicalShadowsBridge.gfy_view_info_lt
#print axioms ClassicalShadowsBridge.Lanes.val_swap
#print axioms ClassicalShadowsBridge.Lanes.val_add
#print axioms ClassicalShadowsBridge.Lanes.val_mul
#print axioms ClassicalShadowsBridge.lane_val
#print axioms ClassicalShadowsBridge.tally_val
#print axioms ClassicalShadowsBridge.laneEstimate_eq_mean
#print axioms ClassicalShadowsBridge.tally_eq_trace
#print axioms ClassicalShadowsBridge.tally_flip
#print axioms ClassicalShadowsBridge.nD_rep
#print axioms ClassicalShadowsBridge.nT_rep
#print axioms ClassicalShadowsBridge.tally_eq_gain
#print axioms ClassicalShadowsBridge.parity_eq_mul
#print axioms ClassicalShadowsBridge.tally_mul_eq
#print axioms ClassicalShadowsBridge.fixture_live_tally
#print axioms ClassicalShadowsBridge.tally_perm
#print axioms ClassicalShadowsBridge.tally_entropy_lt
#print axioms ClassicalShadowsBridge.snap_gaussian
#print axioms ClassicalShadowsBridge.chebyshev
#print axioms ClassicalShadowsBridge.median_within
#print axioms ClassicalShadowsBridge.scale_of_agree
#print axioms ClassicalShadowsBridge.scale_of_disagree
#print axioms ClassicalShadowsBridge.sum_scale
#print axioms ClassicalShadowsBridge.multi_unbiased
#print axioms ClassicalShadowsBridge.multi_second_moment
#print axioms ClassicalShadowsBridge.scale_one
#print axioms ClassicalShadowsBridge.multi_variance_le
#print axioms ClassicalShadowsBridge.mean_flipNoise
#print axioms ClassicalShadowsBridge.flipNoise_comp
#print axioms ClassicalShadowsBridge.leak_eq
#print axioms ClassicalShadowsBridge.csign_attenuation
#print axioms ClassicalShadowsBridge.csign_step
#print axioms ClassicalShadowsBridge.csign_corrected
