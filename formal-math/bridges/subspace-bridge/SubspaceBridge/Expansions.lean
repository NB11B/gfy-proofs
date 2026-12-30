import SubspaceBridge.Core
import SubspaceBridge.Tightenings
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# SubspaceBridge.Expansions

Genuine mathematical expansions connecting the Leibniz–Bocker framework, DTBR's
determination-map viewpoint, quantum dynamics, and the recursion layer:

1. **Grassmann chordal distance via projectors:** `d_chord(P, Q) = (1/√2) ‖P - Q‖_F`
   is a gauge-invariant metric on orthogonal projectors, equals `sin(arccos |⟨u, v⟩|)`
   in rank 1, and satisfies `d_chord²(P, Q) = (tr P + tr Q)/2 - tr(P Q)`.
2. **Determination-map quotient (`Gr(k, n) = Frame / O(k)`):** Two orthonormal `k`-frames
   have the same projector iff they lie in the same `O(k)`-orbit (`E₂ = E₁ Q`), so a
   readout on frames factors through `Gr(k, n)` iff it is `O(k)`-invariant.
3. **Kato / Heisenberg commutator evolution & Sylvester identity:** For any tangent `Ṗ` to
   orthogonal projectors, `K = [Ṗ, P]` is skew-symmetric and generates `Ṗ = [K, P]`
   (real analogue of the quantum von Neumann / Heisenberg equation), while differentiating
   `[C, P] = 0` yields the Sylvester perturbation equation `[C, Ṗ] = [P, Ċ]`.
4. **Power iteration & Oja's rule (Recursion layer):** Exact closed-form Rayleigh-quotient
   and Grassmann chordal-distance convergence at geometric rate `(l₁ / l₀)^{2m}` for power
   iteration, plus exact tangent-orthogonality and unit-eigenvector fixed points of Oja's
   iteration (Ref. [7] in the Leibniz–Bocker paper).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

namespace SubspaceBridge.Expansions

open Matrix Finset Filter Topology SubspaceBridge.Core
open scoped BigOperators

/-! ## 1. Grassmann chordal distance via projectors -/

/-- Squared Frobenius norm `‖A‖_F² = tr(Aᵀ A) = ∑_{i, j} A_{ij}²`. -/
def frobSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Aᵀ * A).trace

/-- Squared Grassmann chordal distance `d_chord²(P, Q) = (1/2) ‖P - Q‖_F²`. -/
def chordalSq {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobSq (P - Q)

/-- Grassmann chordal distance `d_chord(P, Q) = √((1/2) ‖P - Q‖_F²)`. -/
def chordalDist {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (chordalSq P Q)

theorem frobSq_eq_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobSq A = ∑ j : Fin n, ∑ i : Fin n, (A i j) ^ 2 := by
  unfold frobSq Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem frobSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum_sq]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _

theorem frobSq_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} : frobSq A = 0 ↔ A = 0 := by
  rw [frobSq_eq_sum_sq]
  constructor
  · intro h
    ext i j
    have hj : ∑ r : Fin n, (A r j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        Finset.sum_nonneg fun r _ => sq_nonneg _).mp h j (Finset.mem_univ j)
    have hi : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hj i (Finset.mem_univ i)
    simpa using sq_eq_zero_iff.mp hi
  · rintro rfl
    simp

theorem chordalSq_nonneg {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ chordalSq P Q :=
  mul_nonneg (by norm_num) (frobSq_nonneg _)

/-- Exact projector formula: `d_chord²(P, Q) = (tr P + tr Q)/2 - tr(P Q)`. -/
theorem chordalSq_orthProj {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    chordalSq P Q = (P.trace + Q.trace) / 2 - (P * Q).trace := by
  unfold chordalSq frobSq
  rw [Matrix.transpose_sub, hP.1, hQ.1]
  have hexp : (P - Q) * (P - Q) = P + Q - P * Q - Q * P := by
    rw [sub_mul, mul_sub, mul_sub, hP.2, hQ.2]
    abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm Q P]
  ring

/-- Rank-1 bridge: for unit vectors `u, v`, `d_chord²(u uᵀ, v vᵀ) = 1 - ⟨u, v⟩²`. -/
theorem chordalSq_rank1 {n : ℕ} {u v : Fin n → ℝ} (hu : sqNorm u = 1) (hv : sqNorm v = 1) :
    chordalSq (outerProd u) (outerProd v) = 1 - (dotProduct u v) ^ 2 := by
  have hPu : IsOrthProj (outerProd u) := by
    constructor
    · unfold Matrix.IsSymm; ext i j; simp [outerProd, Matrix.vecMulVec, mul_comm]
    · ext i j
      rw [Matrix.mul_apply]
      simp only [outerProd, Matrix.vecMulVec_apply]
      calc
        ∑ k : Fin n, u i * u k * (u k * u j)
          = (u i * u j) * ∑ k : Fin n, u k * u k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = u i * u j := by change (u i * u j) * sqNorm u = _; rw [hu, mul_one]
  have hPv : IsOrthProj (outerProd v) := by
    constructor
    · unfold Matrix.IsSymm; ext i j; simp [outerProd, Matrix.vecMulVec, mul_comm]
    · ext i j
      rw [Matrix.mul_apply]
      simp only [outerProd, Matrix.vecMulVec_apply]
      calc
        ∑ k : Fin n, v i * v k * (v k * v j)
          = (v i * v j) * ∑ k : Fin n, v k * v k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = v i * v j := by change (v i * v j) * sqNorm v = _; rw [hv, mul_one]
  have htru : (outerProd u).trace = 1 := by
    unfold Matrix.trace Matrix.diag outerProd Matrix.vecMulVec
    exact hu
  have htrv : (outerProd v).trace = 1 := by
    unfold Matrix.trace Matrix.diag outerProd Matrix.vecMulVec
    exact hv
  have htruv : (outerProd u * outerProd v).trace = (dotProduct u v) ^ 2 := by
    rw [trace_mul_outerProd, outerProd_quadForm, dotProduct_comm]
  rw [chordalSq_orthProj hPu hPv, htru, htrv, htruv]
  ring

/-- Rank-1 principal-angle bridge: `d_chord(u uᵀ, v vᵀ) = sin(arccos |⟨u, v⟩|)`. -/
theorem chordalDist_rank1_eq_sin_arccos {n : ℕ} {u v : Fin n → ℝ}
    (hu : sqNorm u = 1) (hv : sqNorm v = 1) :
    chordalDist (outerProd u) (outerProd v) = Real.sin (Real.arccos |dotProduct u v|) := by
  unfold chordalDist
  rw [chordalSq_rank1 hu hv, Real.sin_arccos, sq_abs]

theorem chordalDist_nonneg {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ chordalDist P Q :=
  Real.sqrt_nonneg _

theorem chordalDist_self {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : chordalDist P P = 0 := by
  unfold chordalDist chordalSq frobSq
  simp

theorem chordalDist_symm {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) :
    chordalDist P Q = chordalDist Q P := by
  unfold chordalDist chordalSq
  congr 2
  rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.sub_apply]
  ring

theorem chordalDist_eq_zero {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ} :
    chordalDist P Q = 0 ↔ P = Q := by
  unfold chordalDist chordalSq
  rw [Real.sqrt_eq_zero (mul_nonneg (by norm_num) (frobSq_nonneg _))]
  constructor
  · intro h
    have h0 : frobSq (P - Q) = 0 := by linarith
    exact sub_eq_zero.mp (frobSq_eq_zero.mp h0)
  · rintro rfl; simp [frobSq]

/-- Frobenius Cauchy–Schwarz inequality: `(tr(Aᵀ B))² ≤ frobSq A * frobSq B`. -/
theorem frob_cauchy_schwarz {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ((Aᵀ * B).trace) ^ 2 ≤ frobSq A * frobSq B := by
  have hquad : ∀ t : ℝ, 0 ≤ frobSq (A + t • B) := fun t => frobSq_nonneg _
  have hexp : ∀ t : ℝ, frobSq (A + t • B) =
      frobSq A + 2 * t * (Aᵀ * B).trace + t ^ 2 * frobSq B := by
    intro t
    unfold frobSq
    rw [Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
    have hsym : (Bᵀ * A).trace = (Aᵀ * B).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsym]
    ring
  by_cases hB : frobSq B = 0
  · have hB0 : B = 0 := frobSq_eq_zero.mp hB
    subst hB0; simp [frobSq]
  · have hBpos : 0 < frobSq B := lt_of_le_of_ne (frobSq_nonneg B) (Ne.symm hB)
    have h := hquad (-(Aᵀ * B).trace / frobSq B)
    rw [hexp] at h
    have hmul : 0 ≤ frobSq B * (frobSq A + 2 * (-(Aᵀ * B).trace / frobSq B) * (Aᵀ * B).trace +
        (-(Aᵀ * B).trace / frobSq B) ^ 2 * frobSq B) := mul_nonneg (le_of_lt hBpos) h
    have hsimp : frobSq B * (frobSq A + 2 * (-(Aᵀ * B).trace / frobSq B) * (Aᵀ * B).trace +
        (-(Aᵀ * B).trace / frobSq B) ^ 2 * frobSq B) =
        frobSq A * frobSq B - ((Aᵀ * B).trace) ^ 2 := by
      field_simp [ne_of_gt hBpos]
      ring
    linarith

/-- Triangle inequality for the Grassmann chordal distance `d_chord`. -/
theorem chordalDist_triangle {n : ℕ} (P Q R : Matrix (Fin n) (Fin n) ℝ) :
    chordalDist P R ≤ chordalDist P Q + chordalDist Q R := by
  let A := P - Q
  let B := Q - R
  have hPR : P - R = A + B := by dsimp [A, B]; abel
  have hcs := frob_cauchy_schwarz A B
  have hAB : (Aᵀ * B).trace ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
    have h1 : (Aᵀ * B).trace ≤ |(Aᵀ * B).trace| := le_abs_self _
    have h2 : |(Aᵀ * B).trace| = Real.sqrt (((Aᵀ * B).trace) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    have h3 : Real.sqrt (((Aᵀ * B).trace) ^ 2) ≤ Real.sqrt (frobSq A * frobSq B) :=
      Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul (frobSq_nonneg A)] at h3
    linarith
  have hsum : frobSq (A + B) = frobSq A + 2 * (Aᵀ * B).trace + frobSq B := by
    unfold frobSq
    rw [Matrix.transpose_add, add_mul, mul_add, mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hsym : (Bᵀ * A).trace = (Aᵀ * B).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsym]; ring
  have hsq : frobSq (A + B) ≤ (Real.sqrt (frobSq A) + Real.sqrt (frobSq B)) ^ 2 := by
    rw [hsum, add_sq, Real.sq_sqrt (frobSq_nonneg A), Real.sq_sqrt (frobSq_nonneg B)]
    linarith
  have hnorm : Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  unfold chordalDist chordalSq
  rw [hPR, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_add]
  exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)

/-! ## 2. Determination-map quotient: `Gr(k, n) = Frame / O(k)` -/

/-- **Proved Bridge (Grassmannian as Determination-Map Quotient of Frames):**
Two orthonormal `k`-frames `E₁, E₂` determine the exact same subspace projector
`E₁ E₁ᵀ = E₂ E₂ᵀ` if and only if they lie in the same `O(k)`-orbit (`E₂ = E₁ Q`). -/
theorem frameProj_eq_iff_orth_orbit {n k : ℕ} {E₁ E₂ : Matrix (Fin n) (Fin k) ℝ}
    (h1 : IsFrame E₁) (h2 : IsFrame E₂) :
    frameProj E₁ = frameProj E₂ ↔
      ∃ Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ E₂ = E₁ * Q := by
  constructor
  · intro heq
    refine ⟨E₁ᵀ * E₂, ?_, ?_, ?_⟩
    · calc
        (E₁ᵀ * E₂)ᵀ * (E₁ᵀ * E₂) = E₂ᵀ * (E₁ * E₁ᵀ) * E₂ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
        _ = E₂ᵀ * frameProj E₂ * E₂ := by rw [← heq]; rfl
        _ = (E₂ᵀ * E₂) * (E₂ᵀ * E₂) := by unfold frameProj; simp [Matrix.mul_assoc]
        _ = 1 := by rw [h2, one_mul]
    · calc
        (E₁ᵀ * E₂) * (E₁ᵀ * E₂)ᵀ = E₁ᵀ * (E₂ * E₂ᵀ) * E₁ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
        _ = E₁ᵀ * frameProj E₁ * E₁ := by rw [heq]; rfl
        _ = (E₁ᵀ * E₁) * (E₁ᵀ * E₁) := by unfold frameProj; simp [Matrix.mul_assoc]
        _ = 1 := by rw [h1, one_mul]
    · calc
        E₂ = E₂ * (1 : Matrix (Fin k) (Fin k) ℝ) := by simp
        _ = E₂ * (E₂ᵀ * E₂) := by rw [h2]
        _ = frameProj E₂ * E₂ := by unfold frameProj; simp [Matrix.mul_assoc]
        _ = frameProj E₁ * E₂ := by rw [heq]
        _ = E₁ * (E₁ᵀ * E₂) := by unfold frameProj; simp [Matrix.mul_assoc]
  · rintro ⟨Q, _, hQT, rfl⟩
    exact (SubspaceBridge.Tightenings.frameProj_gauge_invariant E₁ hQT).symm

/-- **Determination-Map Factorization on `Gr(k, n)`:**
A readout `f` on orthonormal `k`-frames factors through the projector map `E ↦ E Eᵀ`
if and only if `f` is invariant under right-multiplication by `O(k)`. -/
theorem factor_through_grassmann_iff_orth_invariant {n k : ℕ} (hk : k ≤ n) {α : Type*}
    (f : {E : Matrix (Fin n) (Fin k) ℝ // IsFrame E} → α) :
    (∃ g : Matrix (Fin n) (Fin n) ℝ → α, ∀ E, f E = g (frameProj E.1)) ↔
      (∀ (E : {E : Matrix (Fin n) (Fin k) ℝ // IsFrame E})
         (Q : Matrix (Fin k) (Fin k) ℝ) (hQ1 : Qᵀ * Q = 1) (_hQ2 : Q * Qᵀ = 1),
         f ⟨E.1 * Q, by
            unfold IsFrame
            calc
              (E.1 * Q)ᵀ * (E.1 * Q) = Qᵀ * (E.1ᵀ * E.1) * Q := by
                rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
              _ = Qᵀ * Q := by rw [E.2]; simp
              _ = 1 := hQ1⟩ = f E) := by
  constructor
  · rintro ⟨g, hg⟩ E Q _ hQ2
    rw [hg, hg, SubspaceBridge.Tightenings.frameProj_gauge_invariant E.1 hQ2]
  · intro hinv
    have hker : ∀ E₁ E₂ : {E : Matrix (Fin n) (Fin k) ℝ // IsFrame E},
        frameProj E₁.1 = frameProj E₂.1 → f E₁ = f E₂ := by
      intro E₁ E₂ heq
      rcases (frameProj_eq_iff_orth_orbit E₁.2 E₂.2).mp heq with ⟨Q, hQ1, hQ2, hE2⟩
      have hsub : E₂ = ⟨E₁.1 * Q, by
            unfold IsFrame
            calc
              (E₁.1 * Q)ᵀ * (E₁.1 * Q) = Qᵀ * (E₁.1ᵀ * E₁.1) * Q := by
                rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
              _ = Qᵀ * Q := by rw [E₁.2]; simp
              _ = 1 := hQ1⟩ := Subtype.ext hE2
      rw [hsub, hinv E₁ Q hQ1 hQ2]
    classical
    let E₀ : {E : Matrix (Fin n) (Fin k) ℝ // IsFrame E} :=
      ⟨leadingFrame (1 : Matrix (Fin n) (Fin n) ℝ) hk,
        leadingFrame_isFrame (by simp) hk⟩
    refine ⟨fun P => if h : ∃ E : {E : Matrix (Fin n) (Fin k) ℝ // IsFrame E}, frameProj E.1 = P
                      then f (Classical.choose h) else f E₀, ?_⟩
    intro E
    have hex : ∃ E' : {E : Matrix (Fin n) (Fin k) ℝ // IsFrame E}, frameProj E'.1 = frameProj E.1 :=
      ⟨E, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact (hker (Classical.choose hex) E (Classical.choose_spec hex)).symm

/-! ## 3. Kato / Heisenberg commutator evolution & Sylvester perturbation identity -/

/-- Matrix commutator `[A, B] = A B - B A`. -/
def comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * B - B * A

/-- First-order tangent condition to the manifold of orthogonal projectors:
`Ṗᵀ = Ṗ` and `Ṗ = Ṗ P + P Ṗ` (obtained by differentiating `Pᵀ = P` and `P² = P`). -/
def IsProjTangent {n : ℕ} (P Pdot : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Pdot.IsSymm ∧ Pdot = Pdot * P + P * Pdot

/-- The Kato / adiabatic generator `K = [Ṗ, P] = Ṗ P - P Ṗ`. -/
def katoGenerator {n : ℕ} (P Pdot : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  comm Pdot P

/-- Tangent vectors to orthogonal projectors are purely off-diagonal with respect to `P`:
`P Ṗ P = 0` and `(I - P) Ṗ (I - P) = 0`. -/
theorem projTangent_off_diagonal {n : ℕ} {P Pdot : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P) (hT : IsProjTangent P Pdot) :
    P * Pdot * P = 0 ∧ (1 - P) * Pdot * (1 - P) = 0 := by
  have h1 : P * Pdot * P = 0 := by
    have hmul : P * Pdot * P = P * (Pdot * P + P * Pdot) * P := by rw [← hT.2]
    rw [mul_add, add_mul] at hmul
    have ha : P * (Pdot * P) * P = P * Pdot * P := by
      simp only [Matrix.mul_assoc, hP.2]
    have hb : P * (P * Pdot) * P = P * Pdot * P := by
      rw [← Matrix.mul_assoc P P Pdot, hP.2]
    rw [ha, hb] at hmul
    -- hmul : P * Pdot * P = P * Pdot * P + P * Pdot * P
    have hzero : P * Pdot * P + P * Pdot * P - P * Pdot * P = P * Pdot * P - P * Pdot * P :=
      congrArg (fun M => M - P * Pdot * P) hmul.symm
    simpa [add_sub_cancel_right, sub_self] using hzero
  have h2 : (1 - P) * Pdot * (1 - P) = 0 := by
    calc
      (1 - P) * Pdot * (1 - P)
        = Pdot - Pdot * P - P * Pdot + P * Pdot * P := by
            rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul]
            abel
      _ = Pdot - (Pdot * P + P * Pdot) + 0 := by rw [h1]; abel
      _ = Pdot - Pdot + 0 := by rw [← hT.2]
      _ = 0 := by simp
  exact ⟨h1, h2⟩

/-- The Kato generator `K = [Ṗ, P]` is skew-symmetric: `Kᵀ = -K`. -/
theorem katoGenerator_skew {n : ℕ} {P Pdot : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P) (hT : IsProjTangent P Pdot) :
    (katoGenerator P Pdot)ᵀ = -katoGenerator P Pdot := by
  unfold katoGenerator comm
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hP.1, hT.1]
  abel

/-- **Proved Bridge (Heisenberg / Kato Commutator Evolution):**
Every tangent evolution `Ṗ` of an orthogonal projector satisfies the exact commutator
equation `Ṗ = [K, P]` with skew-symmetric generator `K = [Ṗ, P]` — the real-orthogonal
counterpart of the quantum von Neumann equation `ρ̇ = [-i H, ρ]`. -/
theorem kato_commutator_evolution {n : ℕ} {P Pdot : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P) (hT : IsProjTangent P Pdot) :
    comm (katoGenerator P Pdot) P = Pdot := by
  have h0 := (projTangent_off_diagonal hP hT).1
  unfold katoGenerator comm
  rw [sub_mul, mul_sub]
  have h1 : Pdot * P * P = Pdot * P := by rw [Matrix.mul_assoc, hP.2]
  have h2 : P * (P * Pdot) = P * Pdot := by rw [← Matrix.mul_assoc, hP.2]
  have h3 : P * (Pdot * P) = 0 := by rw [← Matrix.mul_assoc]; exact h0
  rw [h1, h2, h3, h0, sub_zero, zero_sub, sub_neg_eq_add, ← hT.2]

/-- **Sylvester / First-Order Perturbation Identity:**
Differentiating `C P = P C` gives `Ċ P + C Ṗ = Ṗ C + P Ċ`, which rearranges identically
to the commutator identity `[C, Ṗ] = [P, Ċ]`. -/
theorem sylvester_commutator_identity {n : ℕ} {C Cdot P Pdot : Matrix (Fin n) (Fin n) ℝ}
    (hdiff : Cdot * P + C * Pdot = Pdot * C + P * Cdot) :
    comm C Pdot = comm P Cdot := by
  unfold comm
  have h := congrArg (fun M => M - Cdot * P - Pdot * C) hdiff
  simpa only [add_sub_cancel_left, add_sub_cancel_right] using
    (by
      have h1 : C * Pdot - Pdot * C = P * Cdot - Cdot * P := by
        calc
          C * Pdot - Pdot * C = (Cdot * P + C * Pdot) - Cdot * P - Pdot * C := by abel
          _ = (Pdot * C + P * Cdot) - Cdot * P - Pdot * C := by rw [hdiff]
          _ = P * Cdot - Cdot * P := by abel
      exact h1)

/-! ## 4. Power iteration and Oja's rule (Recursion layer bridge) -/

/-- `m`-step power iterate `Cᵐ v₀`. -/
def powerIter {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v₀ : Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  (C ^ m).mulVec v₀

/-- Rayleigh quotient `R_C(v) = (vᵀ C v) / ‖v‖²`. -/
def rayleigh {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (C.mulVec v) / sqNorm v

/-- Normalized rank-1 projector `(v vᵀ) / ‖v‖²` of a nonzero vector `v`. -/
def normalizedProj {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (sqNorm v)⁻¹ • outerProd v

theorem powerIter_diag2 (l₀ l₁ c₀ c₁ : ℝ) (m : ℕ) :
    powerIter (Matrix.diagonal ![l₀, l₁]) ![c₀, c₁] m = ![l₀ ^ m * c₀, l₁ ^ m * c₁] := by
  unfold powerIter
  rw [Matrix.diagonal_pow]
  ext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- **Proved Bridge (Power Iteration Rayleigh Error Formula):**
For `C = diag(l₀, l₁)` with `l₀ > 0`, `c₀ ≠ 0`, the Rayleigh quotient of `Cᵐ v₀` satisfies
the exact closed-form geometric error law with ratio `r = (l₁ / l₀)²`. -/
theorem powerIter_rayleigh_error {l₀ l₁ c₀ c₁ : ℝ} (hl₀ : 0 < l₀) (hc₀ : c₀ ≠ 0) (m : ℕ) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![l₀, l₁]
    let v₀ : Fin 2 → ℝ := ![c₀, c₁]
    l₀ - rayleigh C (powerIter C v₀ m) =
      (l₀ - l₁) * (c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) / (c₀ ^ 2 + c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) := by
  intro C v₀
  rw [powerIter_diag2]
  have hlm : l₀ ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hl₀)
  have hl2m : (l₀ ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 hlm
  have hden_pos : 0 < c₀ ^ 2 + c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m := by
    have hc0 : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hc₀
    have hc1 : 0 ≤ c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m := by positivity
    linarith
  have hnorm_pos : 0 < (l₀ ^ m * c₀) ^ 2 + (l₁ ^ m * c₁) ^ 2 := by
    have h1 : 0 < (l₀ ^ m * c₀) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hlm hc₀)
    have h2 : 0 ≤ (l₁ ^ m * c₁) ^ 2 := sq_nonneg _
    linarith
  unfold rayleigh sqNorm dotProduct
  simp only [C, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  have hpow : ((l₁ / l₀) ^ 2) ^ m = (l₁ ^ m) ^ 2 / (l₀ ^ m) ^ 2 := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 m, pow_mul, pow_mul]
  rw [hpow]
  have hden1 : l₀ ^ m * c₀ * (l₀ ^ m * c₀) + l₁ ^ m * c₁ * (l₁ ^ m * c₁) ≠ 0 := by
    nlinarith [hnorm_pos]
  have hden2 : c₀ ^ 2 + c₁ ^ 2 * ((l₁ ^ m) ^ 2 / (l₀ ^ m) ^ 2) ≠ 0 := by
    rw [← hpow]; exact ne_of_gt hden_pos
  field_simp [hden1, hden2, hl2m]
  ring

/-- **Proved Bridge (Power Iteration Convergence to Leading Eigenvalue):**
Whenever `0 ≤ l₁ < l₀` and `c₀ ≠ 0`, the Rayleigh quotient of `Cᵐ v₀` converges to `l₀`
as `m → ∞`. -/
theorem powerIter_rayleigh_tendsto {l₀ l₁ c₀ c₁ : ℝ}
    (hl₁ : 0 ≤ l₁) (hgap : l₁ < l₀) (hc₀ : c₀ ≠ 0) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![l₀, l₁]
    let v₀ : Fin 2 → ℝ := ![c₀, c₁]
    Tendsto (fun m => rayleigh C (powerIter C v₀ m)) atTop (nhds l₀) := by
  intro C v₀
  have hl₀ : 0 < l₀ := lt_of_le_of_lt hl₁ hgap
  have hr_nonneg : 0 ≤ (l₁ / l₀) ^ 2 := sq_nonneg _
  have hr_lt1 : (l₁ / l₀) ^ 2 < 1 := by
    have hq : l₁ / l₀ < 1 := (div_lt_one hl₀).mpr hgap
    have hq0 : 0 ≤ l₁ / l₀ := div_nonneg hl₁ (le_of_lt hl₀)
    nlinarith
  have hpow0 : Tendsto (fun m : ℕ => ((l₁ / l₀) ^ 2) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
  have hnum : Tendsto (fun m : ℕ => (l₀ - l₁) * (c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m)) atTop (nhds 0) := by
    simpa using ((hpow0.const_mul (c₁ ^ 2)).const_mul (l₀ - l₁))
  have hden : Tendsto (fun m : ℕ => c₀ ^ 2 + c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) atTop (nhds (c₀ ^ 2)) := by
    simpa using (tendsto_const_nhds.add (hpow0.const_mul (c₁ ^ 2)))
  have herr : Tendsto (fun m : ℕ => l₀ - rayleigh C (powerIter C v₀ m)) atTop (nhds 0) := by
    have heq : (fun m => l₀ - rayleigh C (powerIter C v₀ m)) =
        fun m => (l₀ - l₁) * (c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) /
          (c₀ ^ 2 + c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) := by
      ext m; exact powerIter_rayleigh_error hl₀ hc₀ m
    rw [heq]
    simpa [Pi.div_def] using hnum.div hden (pow_ne_zero 2 hc₀)
  have hfin : Tendsto (fun m : ℕ => l₀ - (l₀ - rayleigh C (powerIter C v₀ m))) atTop (nhds (l₀ - 0)) :=
    tendsto_const_nhds.sub herr
  simpa using hfin


/-- **Proved Bridge (Power Iteration Grassmann Chordal Convergence):**
For `C = diag(l₀, l₁)` with `0 ≤ l₁ < l₀` and `c₀ ≠ 0`, the squared Grassmann chordal
distance between the rank-1 iterate projector `normalizedProj (Cᵐ v₀)` and the true leading
subspace projector `P₀ = diag(1, 0)` equals `c₁² (l₁/l₀)^{2m} / (c₀² + c₁² (l₁/l₀)^{2m})`
and converges to `0`. -/
theorem powerIter_chordalSq_tendsto {l₀ l₁ c₀ c₁ : ℝ}
    (hl₁ : 0 ≤ l₁) (hgap : l₁ < l₀) (hc₀ : c₀ ≠ 0) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![l₀, l₁]
    let v₀ : Fin 2 → ℝ := ![c₀, c₁]
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
    Tendsto (fun m => chordalSq (normalizedProj (powerIter C v₀ m)) P₀) atTop (nhds 0) := by
  intro C v₀ P₀
  have hl₀ : 0 < l₀ := lt_of_le_of_lt hl₁ hgap
  have hformula : ∀ m : ℕ, chordalSq (normalizedProj (powerIter C v₀ m)) P₀ =
      (c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) / (c₀ ^ 2 + c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) := by
    intro m
    rw [powerIter_diag2]
    have hlm : l₀ ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hl₀)
    have hl2m : (l₀ ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 hlm
    have hpow : ((l₁ / l₀) ^ 2) ^ m = (l₁ ^ m) ^ 2 / (l₀ ^ m) ^ 2 := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 m, pow_mul, pow_mul]
    have hden_pos : 0 < c₀ ^ 2 + c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m := by
      have h1 : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hc₀
      have h2 : 0 ≤ c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m := by positivity
      linarith
    have hnorm_pos : 0 < (l₀ ^ m * c₀) ^ 2 + (l₁ ^ m * c₁) ^ 2 := by
      have h1 : 0 < (l₀ ^ m * c₀) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hlm hc₀)
      have h2 : 0 ≤ (l₁ ^ m * c₁) ^ 2 := sq_nonneg _
      linarith
    let v : Fin 2 → ℝ := ![l₀ ^ m * c₀, l₁ ^ m * c₁]
    have hsqv : sqNorm v = (l₀ ^ m * c₀) ^ 2 + (l₁ ^ m * c₁) ^ 2 := by
      simp [v, sqNorm, dotProduct, Fin.sum_univ_two, sq]
    have hsqv_pos : 0 < sqNorm v := by rw [hsqv]; exact hnorm_pos
    let u : Fin 2 → ℝ := (Real.sqrt (sqNorm v))⁻¹ • v
    let e0 : Fin 2 → ℝ := ![1, 0]
    have hu : sqNorm u = 1 := by
      unfold sqNorm u
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← mul_inv, Real.mul_self_sqrt (le_of_lt hsqv_pos)]
      exact inv_mul_cancel₀ (ne_of_gt hsqv_pos)
    have he0 : sqNorm e0 = 1 := by simp [e0, sqNorm, dotProduct, Fin.sum_univ_two]
    have hnormProj : normalizedProj v = outerProd u := by
      ext i j
      simp only [normalizedProj, outerProd, u, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Pi.smul_apply]
      calc
        (sqNorm v)⁻¹ * (v i * v j)
          = ((Real.sqrt (sqNorm v))⁻¹ * (Real.sqrt (sqNorm v))⁻¹) * (v i * v j) := by
              rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hsqv_pos)]
        _ = (Real.sqrt (sqNorm v))⁻¹ * v i * ((Real.sqrt (sqNorm v))⁻¹ * v j) := by ring
    have hP0 : P₀ = outerProd e0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, outerProd, e0, Matrix.vecMulVec]
    change chordalSq (normalizedProj v) P₀ = _
    rw [hnormProj, hP0, chordalSq_rank1 hu he0]
    have hdot : (dotProduct u e0) ^ 2 = (l₀ ^ m * c₀) ^ 2 / sqNorm v := by
      have h1 : dotProduct u e0 = (Real.sqrt (sqNorm v))⁻¹ * (l₀ ^ m * c₀) := by
        simp [u, v, e0, dotProduct, Fin.sum_univ_two]
      rw [h1, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hsqv_pos), div_eq_inv_mul]
    rw [hdot, hsqv, hpow]
    have hden1 : (l₀ ^ m * c₀) ^ 2 + (l₁ ^ m * c₁) ^ 2 ≠ 0 := ne_of_gt hnorm_pos
    have hden2 : c₀ ^ 2 + c₁ ^ 2 * ((l₁ ^ m) ^ 2 / (l₀ ^ m) ^ 2) ≠ 0 := by
      rw [← hpow]; exact ne_of_gt hden_pos
    field_simp [hden1, hden2, hl2m]
    ring
  have hr_nonneg : 0 ≤ (l₁ / l₀) ^ 2 := sq_nonneg _
  have hr_lt1 : (l₁ / l₀) ^ 2 < 1 := by
    have hq : l₁ / l₀ < 1 := (div_lt_one hl₀).mpr hgap
    have hq0 : 0 ≤ l₁ / l₀ := div_nonneg hl₁ (le_of_lt hl₀)
    nlinarith
  have hpow0 : Tendsto (fun m : ℕ => ((l₁ / l₀) ^ 2) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
  have hnum : Tendsto (fun m : ℕ => c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) atTop (nhds 0) := by
    simpa using hpow0.const_mul (c₁ ^ 2)
  have hden : Tendsto (fun m : ℕ => c₀ ^ 2 + c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) atTop (nhds (c₀ ^ 2)) := by
    simpa using tendsto_const_nhds.add (hpow0.const_mul (c₁ ^ 2))
  have heq : (fun m => chordalSq (normalizedProj (powerIter C v₀ m)) P₀) =
      fun m => (c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) / (c₀ ^ 2 + c₁ ^ 2 * ((l₁ / l₀) ^ 2) ^ m) :=
    funext hformula
  rw [heq]
  simpa [Pi.div_def] using hnum.div hden (pow_ne_zero 2 hc₀)

/-- **Oja's Rule (Ref. [7] in Leibniz–Bocker):**
Single Oja update step `w ↦ w + η (C w - (wᵀ C w) w)`. -/
def ojaStep {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  w + η • (C.mulVec w - (dotProduct w (C.mulVec w)) • w)

/-- The Oja update vector `δ = C w - (wᵀ C w) w` is orthogonal to any unit vector `w`,
i.e., it lies in the tangent space `T_w S^{n-1}` (Grassmann tangent space for `k = 1`). -/
theorem ojaStep_tangent_orth {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ}
    (hunit : sqNorm w = 1) :
    dotProduct w (C.mulVec w - (dotProduct w (C.mulVec w)) • w) = 0 := by
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change dotProduct w (C.mulVec w) - dotProduct w (C.mulVec w) * sqNorm w = 0
  rw [hunit, mul_one, sub_self]

/-- Every unit eigenvector of `C` is an exact fixed point of Oja's iteration for any step size `η`. -/
theorem ojaStep_fixed_point_of_unit_eigen {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    {w : Fin n → ℝ} {lam : ℝ} (heig : C.mulVec w = lam • w) (hunit : sqNorm w = 1) :
    ojaStep C η w = w := by
  unfold ojaStep
  rw [heig, dotProduct_smul, smul_eq_mul]
  change w + η • (lam • w - (lam * sqNorm w) • w) = w
  rw [hunit, mul_one, sub_self, smul_zero, add_zero]

end SubspaceBridge.Expansions
