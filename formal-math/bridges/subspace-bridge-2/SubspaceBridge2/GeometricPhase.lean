import SubspaceBridge2.Base
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# SubspaceBridge2.GeometricPhase

Priority 3: Discrete geometric phase — the Bargmann invariant / Pancharatnam phase
of closed loops of rank-1 projectors, its `ℤ₂` holonomy sign in the real case,
and an honest Created bridge to real loops in the DTBR tetrahedron (`Δ³` centered
simplex vertices and `pairProj4` antisymmetric edge-mode kernels).
-/

namespace SubspaceBridge2.GeometricPhase

open Matrix Finset
open SubspaceBridge2.Base

/-! ## 1. Complex rank-1 projectors and the Bargmann invariant -/

/-- Physicist's Hermitian inner product `⟨u | v⟩ = ∑ i, star (u i) * v i`. -/
def cInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

/-- Complex rank-1 outer product `|ψ⟩⟨ψ|`. -/
def cOuterProd {n : ℕ} (ψ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

theorem cOuterProd_isHermitian {n : ℕ} (ψ : Fin n → ℂ) :
    (cOuterProd ψ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, cOuterProd, Matrix.of_apply, star_mul', star_star, mul_comm]

theorem cOuterProd_trace {n : ℕ} (ψ : Fin n → ℂ) :
    (cOuterProd ψ).trace = cInner ψ ψ := by
  simp only [Matrix.trace, Matrix.diag, cOuterProd, Matrix.of_apply, cInner]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cOuterProd_mul_cOuterProd {n : ℕ} (u v : Fin n → ℂ) :
    cOuterProd u * cOuterProd v =
      cInner u v • Matrix.of (fun i j => u i * star (v j)) := by
  ext i j
  simp only [Matrix.mul_apply, cOuterProd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, cInner]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem cOuterProd_idemp {n : ℕ} {ψ : Fin n → ℂ} (hψ : cInner ψ ψ = 1) :
    cOuterProd ψ * cOuterProd ψ = cOuterProd ψ := by
  rw [cOuterProd_mul_cOuterProd, hψ, one_smul]
  rfl

/-- `U(1)` gauge invariance: multiplying `ψ` by a unit-modulus complex phase leaves
`|ψ⟩⟨ψ|` unchanged. -/
theorem cOuterProd_gauge_inv {n : ℕ} (z : ℂ) (hz : z * star z = 1) (ψ : Fin n → ℂ) :
    cOuterProd (fun i => z * ψ i) = cOuterProd ψ := by
  ext i j
  simp only [cOuterProd, Matrix.of_apply, star_mul']
  calc
    z * ψ i * (star z * star (ψ j)) = (z * star z) * (ψ i * star (ψ j)) := by ring
    _ = ψ i * star (ψ j) := by rw [hz, one_mul]

/-- The 3-point Bargmann invariant `Δ₃(P₁, P₂, P₃) = tr(P₁ P₂ P₃)`. -/
def bargmann3 {n : ℕ} (P₁ P₂ P₃ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (P₁ * P₂ * P₃).trace

/-- The 4-point Bargmann invariant `Δ₄(P₁, P₂, P₃, P₄) = tr(P₁ P₂ P₃ P₄)`. -/
def bargmann4 {n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (P₁ * P₂ * P₃ * P₄).trace

/-- Fundamental Bargmann / Pancharatnam identity for 3 rank-1 projectors:
`tr(|ψ₁⟩⟨ψ₁| |ψ₂⟩⟨ψ₂| |ψ₃⟩⟨ψ₃|) = ⟨ψ₁|ψ₂⟩ ⟨ψ₂|ψ₃⟩ ⟨ψ₃|ψ₁⟩`. -/
theorem bargmann3_eq_cInner_prod {n : ℕ} (ψ₁ ψ₂ ψ₃ : Fin n → ℂ) :
    bargmann3 (cOuterProd ψ₁) (cOuterProd ψ₂) (cOuterProd ψ₃) =
      cInner ψ₁ ψ₂ * cInner ψ₂ ψ₃ * cInner ψ₃ ψ₁ := by
  unfold bargmann3
  rw [cOuterProd_mul_cOuterProd]
  have hmul : (cInner ψ₁ ψ₂ • Matrix.of fun i j => ψ₁ i * star (ψ₂ j)) * cOuterProd ψ₃ =
      (cInner ψ₁ ψ₂ * cInner ψ₂ ψ₃) • Matrix.of (fun i j => ψ₁ i * star (ψ₃ j)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      cOuterProd, Matrix.of_apply, cInner]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hmul, Matrix.trace_smul, smul_eq_mul]
  have htr : (Matrix.of fun i j => ψ₁ i * star (ψ₃ j)).trace = cInner ψ₃ ψ₁ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, cInner]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [htr]

/-- 4-point Bargmann identity for rank-1 projectors. -/
theorem bargmann4_eq_cInner_prod {n : ℕ} (ψ₁ ψ₂ ψ₃ ψ₄ : Fin n → ℂ) :
    bargmann4 (cOuterProd ψ₁) (cOuterProd ψ₂) (cOuterProd ψ₃) (cOuterProd ψ₄) =
      cInner ψ₁ ψ₂ * cInner ψ₂ ψ₃ * cInner ψ₃ ψ₄ * cInner ψ₄ ψ₁ := by
  unfold bargmann4
  have h12 : cOuterProd ψ₁ * cOuterProd ψ₂ =
      cInner ψ₁ ψ₂ • Matrix.of (fun i j => ψ₁ i * star (ψ₂ j)) := cOuterProd_mul_cOuterProd ψ₁ ψ₂
  have h34 : cOuterProd ψ₃ * cOuterProd ψ₄ =
      cInner ψ₃ ψ₄ • Matrix.of (fun i j => ψ₃ i * star (ψ₄ j)) := cOuterProd_mul_cOuterProd ψ₃ ψ₄
  have hassoc : cOuterProd ψ₁ * cOuterProd ψ₂ * cOuterProd ψ₃ * cOuterProd ψ₄ =
      (cOuterProd ψ₁ * cOuterProd ψ₂) * (cOuterProd ψ₃ * cOuterProd ψ₄) := by
    simp [Matrix.mul_assoc]
  rw [hassoc, h12, h34, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hprod : (Matrix.of fun i j => ψ₁ i * star (ψ₂ j)) * (Matrix.of fun i j => ψ₃ i * star (ψ₄ j)) =
      cInner ψ₂ ψ₃ • Matrix.of (fun i j => ψ₁ i * star (ψ₄ j)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, cInner]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hprod, Matrix.trace_smul, smul_eq_mul]
  have htr : (Matrix.of fun i j => ψ₁ i * star (ψ₄ j)).trace = cInner ψ₄ ψ₁ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, cInner]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [htr]; ring

/-- Cyclic invariance of the 3-point Bargmann invariant. -/
theorem bargmann3_cyclic {n : ℕ} (P₁ P₂ P₃ : Matrix (Fin n) (Fin n) ℂ) :
    bargmann3 P₁ P₂ P₃ = bargmann3 P₂ P₃ P₁ := by
  unfold bargmann3
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]

/-- Reversing a loop of Hermitian projectors conjugates the Bargmann invariant
(negating the Pancharatnam phase). -/
theorem bargmann3_conj_reverse {n : ℕ} {P₁ P₂ P₃ : Matrix (Fin n) (Fin n) ℂ}
    (h1 : P₁.IsHermitian) (h2 : P₂.IsHermitian) (h3 : P₃.IsHermitian) :
    star (bargmann3 P₁ P₂ P₃) = bargmann3 P₃ P₂ P₁ := by
  unfold bargmann3
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      h1.eq, h2.eq, h3.eq, Matrix.mul_assoc]

/-! ## 2. Bloch-sphere octant witness: Pancharatnam phase `π / 4 = Ω / 2` -/

noncomputable def ket0 : Fin 2 → ℂ := ![1, 0]
noncomputable def ketPlus : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
noncomputable def ketPlusI : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I]

theorem ket0_unit : cInner ket0 ket0 = 1 := by
  simp [cInner, ket0, Fin.sum_univ_two]

theorem ketPlus_unit : cInner ketPlus ketPlus = 1 := by
  simp only [cInner, ketPlus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal]
  norm_cast
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]
  linarith

theorem ketPlusI_unit : cInner ketPlusI ketPlusI = 1 := by
  simp only [cInner, ketPlusI, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hne]; linarith
    rw [← Complex.ofReal_mul, hr]; push_cast; rfl
  calc
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * -Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
      = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-(Complex.I * Complex.I)) := by ring
    _ = (1 / 2 : ℂ) + (1 / 2 : ℂ) * (-(-1)) := by rw [h2, Complex.I_mul_I]
    _ = 1 := by ring

/-- The spherical octant loop `|0⟩ → |+⟩ → |+i⟩ → |0⟩` on the Bloch sphere has
Bargmann invariant `(1 + i) / 4 = (√2 / 4) exp(i π / 4)`, exhibiting the exact
Pancharatnam / Berry phase `γ_P = π / 4 = Ω / 2`. -/
theorem bloch_octant_bargmann3 :
    bargmann3 (cOuterProd ket0) (cOuterProd ketPlus) (cOuterProd ketPlusI) =
      (1 + Complex.I) / 4 := by
  rw [bargmann3_eq_cInner_prod]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hne]; linarith
    rw [← Complex.ofReal_mul, hr]; push_cast; rfl
  have h0p : cInner ket0 ketPlus = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [cInner, ket0, ketPlus, Fin.sum_univ_two]
  have hpi : cInner ketPlus ketPlusI = (1 + Complex.I) / 2 := by
    simp only [cInner, ketPlus, ketPlusI, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + Complex.I) := by ring
      _ = (1 / 2 : ℂ) * (1 + Complex.I) := by rw [hsq]
      _ = (1 + Complex.I) / 2 := by ring
  have hi0 : cInner ketPlusI ket0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [cInner, ketPlusI, ket0, Fin.sum_univ_two]
  rw [h0p, hpi, hi0]
  calc
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
      = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * ((1 + Complex.I) / 2) := by ring
    _ = (1 / 2 : ℂ) * ((1 + Complex.I) / 2) := by rw [hsq]
    _ = (1 + Complex.I) / 4 := by ring

theorem bloch_octant_polar_form :
    bargmann3 (cOuterProd ket0) (cOuterProd ketPlus) (cOuterProd ketPlusI) =
      ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  rw [bloch_octant_bargmann3, Complex.exp_mul_I]
  have hcos : Complex.cos (Real.pi / 4 : ℝ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin (Real.pi / 4 : ℝ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [hcos, hsin]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  calc
    (1 + Complex.I) / 4
      = (2 * (1 + Complex.I)) / 8 := by ring
    _ = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)) / 8 := by rw [hsq]
    _ = ((Real.sqrt 2 / 4 : ℝ) : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring

/-! ## 3. Real `ℤ₂` holonomy sign -/

/-- Real Euclidean inner product `⟨u, v⟩`. -/
def rInner {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Real 3-point Bargmann invariant `tr(P₁ P₂ P₃)`. -/
def realBargmann3 {n : ℕ} (P₁ P₂ P₃ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (P₁ * P₂ * P₃).trace

/-- Real 4-point Bargmann invariant `tr(P₁ P₂ P₃ P₄)`. -/
def realBargmann4 {n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (P₁ * P₂ * P₃ * P₄).trace

/-- Discrete `ℤ₂` holonomy sign of a non-degenerate real loop (`+1` trivial, `-1` Möbius/non-trivial, `0` degenerate). -/
noncomputable def realHolonomySign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- `O(1) = {±1}` gauge invariance of real rank-1 projectors. -/
theorem outerProd_sign_inv {n : ℕ} (s : ℝ) (hs : s ^ 2 = 1) (u : Fin n → ℝ) :
    outerProd (fun i => s * u i) = outerProd u := by
  ext i j
  simp only [outerProd, Matrix.vecMulVec_apply]
  calc
    s * u i * (s * u j) = s ^ 2 * (u i * u j) := by ring
    _ = u i * u j := by rw [hs, one_mul]

theorem realBargmann3_eq_inner_prod {n : ℕ} (u v w : Fin n → ℝ) :
    realBargmann3 (outerProd u) (outerProd v) (outerProd w) =
      rInner u v * rInner v w * rInner w u := by
  unfold realBargmann3
  have h12 : outerProd u * outerProd v = rInner u v • Matrix.of (fun i j => u i * v j) := by
    ext i j
    simp only [Matrix.mul_apply, outerProd, Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, rInner]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h12]
  have h123 : (rInner u v • Matrix.of fun i j => u i * v j) * outerProd w =
      (rInner u v * rInner v w) • Matrix.of (fun i j => u i * w j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      outerProd, Matrix.vecMulVec_apply, Matrix.of_apply, rInner]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h123, Matrix.trace_smul, smul_eq_mul]
  have htr : (Matrix.of fun i j => u i * w j).trace = rInner w u := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, rInner]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [htr]

theorem realBargmann4_eq_inner_prod {n : ℕ} (u₁ u₂ u₃ u₄ : Fin n → ℝ) :
    realBargmann4 (outerProd u₁) (outerProd u₂) (outerProd u₃) (outerProd u₄) =
      rInner u₁ u₂ * rInner u₂ u₃ * rInner u₃ u₄ * rInner u₄ u₁ := by
  unfold realBargmann4
  have h12 : outerProd u₁ * outerProd u₂ = rInner u₁ u₂ • Matrix.of (fun i j => u₁ i * u₂ j) := by
    ext i j
    simp only [Matrix.mul_apply, outerProd, Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, rInner]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h34 : outerProd u₃ * outerProd u₄ = rInner u₃ u₄ • Matrix.of (fun i j => u₃ i * u₄ j) := by
    ext i j
    simp only [Matrix.mul_apply, outerProd, Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, rInner]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hassoc : outerProd u₁ * outerProd u₂ * outerProd u₃ * outerProd u₄ =
      (outerProd u₁ * outerProd u₂) * (outerProd u₃ * outerProd u₄) := by
    simp [Matrix.mul_assoc]
  rw [hassoc, h12, h34, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hprod : (Matrix.of fun i j => u₁ i * u₂ j) * (Matrix.of fun i j => u₃ i * u₄ j) =
      rInner u₂ u₃ • Matrix.of (fun i j => u₁ i * u₄ j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, rInner]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hprod, Matrix.trace_smul, smul_eq_mul]
  have htr : (Matrix.of fun i j => u₁ i * u₄ j).trace = rInner u₄ u₁ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, rInner]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [htr]; ring

/-- In the real case, reversing a loop of symmetric projectors preserves the Bargmann invariant
(so `ℤ₂` holonomy is orientation-independent). -/
theorem realBargmann3_reverse {n : ℕ} {P₁ P₂ P₃ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : P₁.IsSymm) (h2 : P₂.IsSymm) (h3 : P₃.IsSymm) :
    realBargmann3 P₃ P₂ P₁ = realBargmann3 P₁ P₂ P₃ := by
  unfold realBargmann3
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      h1.eq, h2.eq, h3.eq, Matrix.mul_assoc]

/-! ### `ℝ²` 3-cycle witness at angles `0, 2π/3, 4π/3` -/

noncomputable def r2Tri0 : Fin 2 → ℝ := ![1, 0]
noncomputable def r2Tri1 : Fin 2 → ℝ := ![-1 / 2, Real.sqrt 3 / 2]
noncomputable def r2Tri2 : Fin 2 → ℝ := ![-1 / 2, -Real.sqrt 3 / 2]

theorem r2Tri_bargmann3 :
    realBargmann3 (outerProd r2Tri0) (outerProd r2Tri1) (outerProd r2Tri2) = -1 / 8 ∧
    realHolonomySign (realBargmann3 (outerProd r2Tri0) (outerProd r2Tri1) (outerProd r2Tri2)) = -1 := by
  have hval : realBargmann3 (outerProd r2Tri0) (outerProd r2Tri1) (outerProd r2Tri2) = -1 / 8 := by
    rw [realBargmann3_eq_inner_prod]
    have h01 : rInner r2Tri0 r2Tri1 = -1 / 2 := by
      simp [rInner, r2Tri0, r2Tri1, Fin.sum_univ_two]
    have h12 : rInner r2Tri1 r2Tri2 = -1 / 2 := by
      simp only [rInner, r2Tri1, r2Tri2, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    have h20 : rInner r2Tri2 r2Tri0 = -1 / 2 := by
      simp [rInner, r2Tri2, r2Tri0, Fin.sum_univ_two]
    rw [h01, h12, h20]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  unfold realHolonomySign
  norm_num

/-! ## 4. Honest Created bridge to real loops in the DTBR tetrahedron (`Δ³`) -/

/-- Normalized centered vertex `v_a = (2 / √3) (e_a - (1/4, 1/4, 1/4, 1/4))` of the regular
tetrahedron `Δ³` in the zero-sum hyperplane `(I - J₄/4) ℝ⁴`. -/
noncomputable def simplexVert (a : Fin 4) : Fin 4 → ℝ :=
  fun i => (2 / Real.sqrt 3) * ((if i = a then (1 : ℝ) else 0) - 1 / 4)

theorem simplexVert_zero_sum (a : Fin 4) :
    ∑ i : Fin 4, simplexVert a i = 0 := by
  unfold simplexVert
  fin_cases a <;> simp [Fin.sum_univ_four] <;> ring

theorem simplexVert_unit (a : Fin 4) :
    rInner (simplexVert a) (simplexVert a) = 1 := by
  unfold rInner simplexVert
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases a <;> simp only [Fin.sum_univ_four] <;> norm_num <;> field_simp [hne] <;> linarith

theorem simplexVert_inner_ne {a b : Fin 4} (hab : a ≠ b) :
    rInner (simplexVert a) (simplexVert b) = -1 / 3 := by
  unfold rInner simplexVert
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases a <;> fin_cases b <;>
    (try contradiction) <;>
    simp only [Fin.sum_univ_four] <;> norm_num <;> field_simp [hne] <;> linarith

/-- **Created bridge (DTBR tetrahedron face 3-cycle):** Every triangular face `(a, b, c)`
of the regular tetrahedron `Δ³` has Bargmann invariant `-1 / 27 < 0` and hence
non-trivial `ℤ₂` holonomy `-1`. -/
theorem dtbr_face_3cycle_bargmann {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    realBargmann3 (outerProd (simplexVert a)) (outerProd (simplexVert b))
      (outerProd (simplexVert c)) = -1 / 27 ∧
    realHolonomySign (realBargmann3 (outerProd (simplexVert a)) (outerProd (simplexVert b))
      (outerProd (simplexVert c))) = -1 := by
  have hval : realBargmann3 (outerProd (simplexVert a)) (outerProd (simplexVert b))
      (outerProd (simplexVert c)) = -1 / 27 := by
    rw [realBargmann3_eq_inner_prod, simplexVert_inner_ne hab, simplexVert_inner_ne hbc,
        simplexVert_inner_ne hca]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]; unfold realHolonomySign; norm_num

/-- **Created bridge (DTBR tetrahedron Coxeter 4-cycle):** Any 4-cycle `(a, b, c, d)` of
distinct vertices of `Δ³` has Bargmann invariant `+1 / 81 > 0` and trivial `ℤ₂` holonomy `+1`. -/
theorem dtbr_coxeter_4cycle_bargmann {a b c d : Fin 4}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    realBargmann4 (outerProd (simplexVert a)) (outerProd (simplexVert b))
      (outerProd (simplexVert c)) (outerProd (simplexVert d)) = 1 / 81 ∧
    realHolonomySign (realBargmann4 (outerProd (simplexVert a)) (outerProd (simplexVert b))
      (outerProd (simplexVert c)) (outerProd (simplexVert d))) = 1 := by
  have hval : realBargmann4 (outerProd (simplexVert a)) (outerProd (simplexVert b))
      (outerProd (simplexVert c)) (outerProd (simplexVert d)) = 1 / 81 := by
    rw [realBargmann4_eq_inner_prod, simplexVert_inner_ne hab, simplexVert_inner_ne hbc,
        simplexVert_inner_ne hcd, simplexVert_inner_ne hda]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]; unfold realHolonomySign; norm_num

/-- Normalized antisymmetric edge mode `w_{ab} = (e_a - e_b) / √2` on `ℝ⁴`, spanning the
1-dimensional kernel of the DTBR pairwise-averaging projector `pairProj4 a b`. -/
noncomputable def edgeMode (a b : Fin 4) : Fin 4 → ℝ :=
  fun i => (1 / Real.sqrt 2) * ((if i = a then (1 : ℝ) else 0) - (if i = b then (1 : ℝ) else 0))

/-- Standalone copy of the DTBR pairwise-averaging projector `pairProj4 a b` on `ℝ⁴`:
`I - |w_{ab}⟩⟨w_{ab}|` averages coordinates `a` and `b` and leaves the other two fixed. -/
noncomputable def pairProj4 (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 - outerProd (edgeMode a b)

theorem edgeMode_unit {a b : Fin 4} (hab : a ≠ b) :
    rInner (edgeMode a b) (edgeMode a b) = 1 := by
  unfold rInner edgeMode
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases a <;> fin_cases b <;>
    (try contradiction) <;>
    simp only [Fin.sum_univ_four] <;> norm_num <;> field_simp [hne] <;> linarith

theorem edgeMode_outerProd_isOrthProj {a b : Fin 4} (hab : a ≠ b) :
    IsOrthProj (outerProd (edgeMode a b)) := by
  refine ⟨?_, ?_⟩
  · ext i j; simp [outerProd, Matrix.vecMulVec_apply, mul_comm]
  · ext i j
    simp only [Matrix.mul_apply, outerProd, Matrix.vecMulVec_apply]
    have hsum : ∑ k : Fin 4, edgeMode a b i * edgeMode a b k * (edgeMode a b k * edgeMode a b j) =
        rInner (edgeMode a b) (edgeMode a b) * (edgeMode a b i * edgeMode a b j) := by
      unfold rInner
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, edgeMode_unit hab, one_mul]

theorem pairProj4_isOrthProj {a b : Fin 4} (hab : a ≠ b) :
    IsOrthProj (pairProj4 a b) := by
  unfold pairProj4
  have hP := edgeMode_outerProd_isOrthProj hab
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hP.1.eq]
  · rw [sub_mul, one_mul, mul_sub, mul_one, hP.2]; abel

theorem pairProj4_kernel_eq_edgeMode {a b : Fin 4} (hab : a ≠ b) :
    pairProj4 a b * outerProd (edgeMode a b) = 0 := by
  unfold pairProj4
  rw [sub_mul, one_mul, (edgeMode_outerProd_isOrthProj hab).2, sub_self]

/-- **Created bridge (DTBR `pairProj4` kernel triangle):** The 3-cycle of antisymmetric edge
modes `(0,1) → (1,2) → (2,0)` around a face of `Δ³` has Bargmann invariant `-1 / 8 < 0`
and non-trivial `ℤ₂` holonomy `-1`. -/
theorem dtbr_edge_triangle_bargmann :
    realBargmann3 (outerProd (edgeMode 0 1)) (outerProd (edgeMode 1 2))
      (outerProd (edgeMode 2 0)) = -1 / 8 ∧
    realHolonomySign (realBargmann3 (outerProd (edgeMode 0 1)) (outerProd (edgeMode 1 2))
      (outerProd (edgeMode 2 0))) = -1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h01_12 : rInner (edgeMode 0 1) (edgeMode 1 2) = -1 / 2 := by
    unfold rInner edgeMode; simp only [Fin.sum_univ_four]; norm_num; field_simp [hne]; linarith
  have h12_20 : rInner (edgeMode 1 2) (edgeMode 2 0) = -1 / 2 := by
    unfold rInner edgeMode; simp only [Fin.sum_univ_four]; norm_num; field_simp [hne]; linarith
  have h20_01 : rInner (edgeMode 2 0) (edgeMode 0 1) = -1 / 2 := by
    unfold rInner edgeMode; simp only [Fin.sum_univ_four]; norm_num; field_simp [hne]; linarith
  have hval : realBargmann3 (outerProd (edgeMode 0 1)) (outerProd (edgeMode 1 2))
      (outerProd (edgeMode 2 0)) = -1 / 8 := by
    rw [realBargmann3_eq_inner_prod, h01_12, h12_20, h20_01]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval]; unfold realHolonomySign; norm_num

/-- **Created bridge (DTBR `pairProj4` kernel 4-cycle):** The 4-cycle of antisymmetric edge
modes `(0,1) → (1,2) → (2,3) → (3,0)` has Bargmann invariant `+1 / 16 > 0` and trivial
`ℤ₂` holonomy `+1`. -/
theorem dtbr_edge_4cycle_bargmann :
    realBargmann4 (outerProd (edgeMode 0 1)) (outerProd (edgeMode 1 2))
      (outerProd (edgeMode 2 3)) (outerProd (edgeMode 3 0)) = 1 / 16 ∧
    realHolonomySign (realBargmann4 (outerProd (edgeMode 0 1)) (outerProd (edgeMode 1 2))
      (outerProd (edgeMode 2 3)) (outerProd (edgeMode 3 0))) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h01_12 : rInner (edgeMode 0 1) (edgeMode 1 2) = -1 / 2 := by
    unfold rInner edgeMode; simp only [Fin.sum_univ_four]; norm_num; field_simp [hne]; linarith
  have h12_23 : rInner (edgeMode 1 2) (edgeMode 2 3) = -1 / 2 := by
    unfold rInner edgeMode; simp only [Fin.sum_univ_four]; norm_num; field_simp [hne]; linarith
  have h23_30 : rInner (edgeMode 2 3) (edgeMode 3 0) = -1 / 2 := by
    unfold rInner edgeMode; simp only [Fin.sum_univ_four]; norm_num; field_simp [hne]; linarith
  have h30_01 : rInner (edgeMode 3 0) (edgeMode 0 1) = -1 / 2 := by
    unfold rInner edgeMode; simp only [Fin.sum_univ_four]; norm_num; field_simp [hne]; linarith
  have hval : realBargmann4 (outerProd (edgeMode 0 1)) (outerProd (edgeMode 1 2))
      (outerProd (edgeMode 2 3)) (outerProd (edgeMode 3 0)) = 1 / 16 := by
    rw [realBargmann4_eq_inner_prod, h01_12, h12_23, h23_30, h30_01]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval]; unfold realHolonomySign; norm_num

end SubspaceBridge2.GeometricPhase
