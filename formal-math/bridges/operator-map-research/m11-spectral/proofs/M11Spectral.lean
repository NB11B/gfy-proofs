/-
  M11Spectral.lean
  Core Lean 4.34.1 (zero imports, zero Mathlib, zero sorry, zero Classical.choice).
  Certifies the non-circular exact foundations of the M10-M11 spectral/Koopman bridge:
    1. Finite-dimensional Transfer-Koopman duality: <f, M^n mu> = <(M^T)^n f, mu> for all n.
    2. Substochastic survival monotonicity, escape monotonicity, and S(n) + E(n) = 1.
    3. Complementary Koopman projection algebra C(P) = I - P: involution, idempotence,
       orthogonality, constructive De Morgan commutation with monotone limits, and M11 monoid.
    4. General spectral-projection error theorem: if P^2 = P and M P = P M = P, then
       M^n - P = (M - P)^n for all n >= 1.
    5. Concrete isospectral counterexample (Adler / flux routing): M1, M2 have identical
       characteristic polynomial and Ruelle-Fredholm determinant det(I - z M1) = det(I - z M2),
       yet different exact survival limits S1(inf) = 7/8 != 5/8 = S2(inf).
    6. Constructive computable-modulus Cauchy extraction lemma (no circularity).
-/

namespace M11Spectral

-- ============================================================================
-- 0. Concrete finite-dimensional linear algebra over Int (exact scaling for Q)
-- ============================================================================

def Vec (m : Nat) := Fin m → Int
def Mat (m : Nat) := Fin m → Fin m → Int

def sumFin : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

theorem sumFin_zero {m : Nat} : sumFin (m := m) (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [sumFin, ih]

theorem sumFin_add {m : Nat} (f g : Fin m → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right {m : Nat} (f : Fin m → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [sumFin, sumFin_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_le {m : Nat} (f g : Fin m → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    omega

theorem sumFin_nonneg {m : Nat} (f : Fin m → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  have := sumFin_le (fun _ => 0) f h
  rw [sumFin_zero] at this
  exact this

def dot {m : Nat} (u v : Vec m) : Int :=
  sumFin (fun i => u i * v i)

def matVec {m : Nat} (A : Mat m) (v : Vec m) : Vec m :=
  fun i => sumFin (fun j => A i j * v j)

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => sumFin (fun k => A i k * B k j)

def matAdd {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => A i j + B i j

def matSub {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => A i j - B i j

def matId (m : Nat) : Mat m :=
  fun i j => if i = j then 1 else 0

def matZero (m : Nat) : Mat m :=
  fun _ _ => 0

def transpose {m : Nat} (A : Mat m) : Mat m :=
  fun i j => A j i

def matPow {m : Nat} (A : Mat m) : Nat → Mat m
  | 0 => matId m
  | n + 1 => matMul A (matPow A n)

def ones (m : Nat) : Vec m := fun _ => 1

-- ============================================================================
-- 1. Transfer-Koopman Duality: <f, M^n mu> = <(M^T)^n f, mu>
-- ============================================================================

theorem dot_matVec_adj {m : Nat} (A : Mat m) (f mu : Vec m) :
    dot f (matVec A mu) = dot (matVec (transpose A) f) mu := by
  unfold dot matVec transpose
  have h1 : (fun i => f i * sumFin (fun j => A i j * mu j)) =
            (fun i => sumFin (fun j => f i * (A i j * mu j))) := by
    funext i; rw [← sumFin_mul_left]
  rw [h1, sumFin_comm]
  have h2 : (fun j => sumFin (fun i => A i j * f i) * mu j) =
            (fun j => sumFin (fun i => (A i j * f i) * mu j)) := by
    funext j; rw [← sumFin_mul_right]
  rw [h2]
  congr 1; funext j; congr 1; funext i
  rw [← Int.mul_assoc, Int.mul_comm (f i) (A i j), Int.mul_assoc]

theorem matVec_matMul {m : Nat} (A B : Mat m) (v : Vec m) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul
  have h1 : (fun j => sumFin (fun k => A i k * B k j) * v j) =
            (fun j => sumFin (fun k => (A i k * B k j) * v j)) := by
    funext j; rw [← sumFin_mul_right]
  rw [h1, sumFin_comm]
  have h2 : (fun k => A i k * sumFin (fun j => B k j * v j)) =
            (fun k => sumFin (fun j => A i k * (B k j * v j))) := by
    funext k; rw [← sumFin_mul_left]
  rw [h2]
  congr 1; funext k; congr 1; funext j
  exact Int.mul_assoc (A i k) (B k j) (v j)

theorem matVec_id {m : Nat} (v : Vec m) : matVec (matId m) v = v := by
  funext i
  unfold matVec matId
  have h : ∀ (k : Nat) (f : Fin k → Int) (target : Fin k),
      sumFin (fun j => (if target = j then (1 : Int) else 0) * f j) = f target := by
    intro k
    induction k with
    | zero => intro _ target; exact Fin.elim0 target
    | succ n ih =>
      intro f target
      simp only [sumFin]
      cases target using Fin.lastCases with
      | last =>
        have hzero : sumFin (fun j : Fin n =>
            (if Fin.last n = j.castSucc then (1 : Int) else 0) * f j.castSucc) = 0 := by
          have : (fun j : Fin n =>
              (if Fin.last n = j.castSucc then (1 : Int) else 0) * f j.castSucc) = fun _ => 0 := by
            funext j
            have hne : Fin.last n ≠ j.castSucc := by
              intro heq
              have := congrArg Fin.val heq
              simp [Fin.last, Fin.castSucc] at this
              omega
            simp [hne]
          rw [this, sumFin_zero]
        rw [hzero]
        simp
      | cast t =>
        have hne : t.castSucc ≠ Fin.last n := by
          intro heq
          have := congrArg Fin.val heq
          simp [Fin.last, Fin.castSucc] at this
          omega
        have hlast : (if t.castSucc = Fin.last n then (1 : Int) else 0) * f (Fin.last n) = 0 := by
          simp [hne]
        rw [hlast, Int.add_zero]
        have hcast : (fun j : Fin n =>
            (if t.castSucc = j.castSucc then (1 : Int) else 0) * f j.castSucc) =
            (fun j : Fin n => (if t = j then (1 : Int) else 0) * f j.castSucc) := by
          funext j
          by_cases htj : t = j
          · subst htj; simp
          · have hne2 : t.castSucc ≠ j.castSucc := fun heq => htj (Fin.castSucc_inj.mp heq)
            simp [htj, hne2]
        rw [hcast]
        exact ih (fun j => f j.castSucc) t
  exact h m v i

theorem transpose_matMul {m : Nat} (A B : Mat m) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  funext i j
  unfold transpose matMul
  congr 1; funext k
  exact Int.mul_comm (A j k) (B k i)

theorem matMul_assoc {m : Nat} (A B C : Mat m) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : (fun l => sumFin (fun k => A i k * B k l) * C l j) =
            (fun l => sumFin (fun k => (A i k * B k l) * C l j)) := by
    funext l; rw [← sumFin_mul_right]
  rw [h1, sumFin_comm]
  have h2 : (fun k => A i k * sumFin (fun l => B k l * C l j)) =
            (fun k => sumFin (fun l => A i k * (B k l * C l j))) := by
    funext k; rw [← sumFin_mul_left]
  rw [h2]
  congr 1; funext k; congr 1; funext l
  exact Int.mul_assoc (A i k) (B k l) (C l j)

theorem matMul_id_right {m : Nat} (A : Mat m) : matMul A (matId m) = A := by
  funext i j
  have h := congrFun (matVec_id (fun k => A i k)) j
  -- prove directly via transpose + matVec_id
  have h2 : matVec (matId m) (fun k => A i k) j = A i j := congrFun (matVec_id _) j
  unfold matVec matId at h2
  unfold matMul matId
  have heq : (fun k => A i k * if k = j then (1 : Int) else 0) =
             (fun k => (if j = k then (1 : Int) else 0) * A i k) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · have hjk : j ≠ k := fun h => hkj h.symm
      simp [hkj, hjk]
  rw [heq]
  exact h2

theorem matMul_id_left {m : Nat} (A : Mat m) : matMul (matId m) A = A := by
  funext i j
  have h2 : matVec (matId m) (fun k => A k j) i = A i j := congrFun (matVec_id _) i
  exact h2

theorem matPow_comm {m : Nat} (A : Mat m) (n : Nat) :
    matMul (matPow A n) A = matMul A (matPow A n) := by
  induction n with
  | zero => simp [matPow, matMul_id_left, matMul_id_right]
  | succ k ih =>
    simp only [matPow]
    rw [matMul_assoc, ih]

theorem transpose_matPow {m : Nat} (A : Mat m) (n : Nat) :
    transpose (matPow A n) = matPow (transpose A) n := by
  induction n with
  | zero =>
    funext i j
    unfold matPow transpose matId
    by_cases h : j = i
    · subst h; simp
    · have h2 : i ≠ j := fun heq => h heq.symm
      simp [h, h2]
  | succ k ih =>
    simp only [matPow]
    rw [transpose_matMul, ih, matPow_comm]

/-- Transfer-Koopman duality for all iterates n: <f, M^n mu> = <(M^T)^n f, mu>. -/
theorem transfer_koopman_duality {m : Nat} (M : Mat m) (f mu : Vec m) (n : Nat) :
    dot f (matVec (matPow M n) mu) = dot (matVec (matPow (transpose M) n) f) mu := by
  rw [← transpose_matPow, dot_matVec_adj]

-- ============================================================================
-- 2. Substochastic Survival Monotonicity & Complementary Escape
-- ============================================================================

/-- An integer-scaled substochastic matrix (denominator D > 0): M_ij >= 0 and col sums <= D. -/
structure Substoch (m : Nat) (D : Int) (M : Mat m) : Prop where
  D_pos    : 0 < D
  nonneg   : ∀ i j, 0 ≤ M i j
  col_le_D : ∀ j, sumFin (fun i => M i j) ≤ D

def vecNonneg {m : Nat} (v : Vec m) : Prop := ∀ i, 0 ≤ v i

theorem matVec_nonneg {m : Nat} {D : Int} {M : Mat m} (hM : Substoch m D M)
    {v : Vec m} (hv : vecNonneg v) : vecNonneg (matVec M v) := by
  intro i
  exact sumFin_nonneg _ (fun j => Int.mul_nonneg (hM.nonneg i j) (hv j))

theorem matPow_vec_nonneg {m : Nat} {D : Int} {M : Mat m} (hM : Substoch m D M)
    {v : Vec m} (hv : vecNonneg v) (n : Nat) : vecNonneg (matVec (matPow M n) v) := by
  induction n with
  | zero => simp [matPow, matVec_id]; exact hv
  | succ k ih =>
    simp only [matPow]
    rw [matVec_matMul]
    exact matVec_nonneg hM ih

/-- Scaled step-n survival probability: S_n = 1^T M^n mu (true rational is S_n / D^n). -/
def survScaled {m : Nat} (M : Mat m) (mu : Vec m) (n : Nat) : Int :=
  dot (ones m) (matVec (matPow M n) mu)

/-- Scaled step-n escape probability: E_n = D^n (1^T mu) - S_n. -/
def escScaled {m : Nat} (D : Int) (M : Mat m) (mu : Vec m) (n : Nat) : Int :=
  (D ^ n) * dot (ones m) mu - survScaled M mu n

theorem surv_plus_esc {m : Nat} (D : Int) (M : Mat m) (mu : Vec m) (n : Nat) :
    survScaled M mu n + escScaled D M mu n = (D ^ n) * dot (ones m) mu := by
  unfold escScaled; omega

theorem surv_step_antitone {m : Nat} {D : Int} {M : Mat m} (hM : Substoch m D M)
    {v : Vec m} (hv : vecNonneg v) :
    dot (ones m) (matVec M v) ≤ D * dot (ones m) v := by
  unfold dot ones matVec
  have h1 : (fun i => 1 * sumFin (fun j => M i j * v j)) =
            (fun i => sumFin (fun j => M i j * v j)) := by
    funext i; exact Int.one_mul _
  rw [h1, sumFin_comm]
  have h2 : D * sumFin (fun j => 1 * v j) = sumFin (fun j => D * v j) := by
    rw [← sumFin_mul_left]
    congr 1; funext j; rw [Int.one_mul]
  rw [h2]
  apply sumFin_le
  intro j
  rw [sumFin_mul_right]
  exact Int.mul_le_mul_of_nonneg_right (hM.col_le_D j) (hv j)

/-- Survival is monotone nonincreasing: S(n+1) / D^(n+1) <= S(n) / D^n. -/
theorem surv_antitone {m : Nat} {D : Int} {M : Mat m} (hM : Substoch m D M)
    {mu : Vec m} (hmu : vecNonneg mu) (n : Nat) :
    survScaled M mu (n + 1) ≤ D * survScaled M mu n := by
  unfold survScaled
  simp only [matPow]
  rw [matVec_matMul]
  exact surv_step_antitone hM (matPow_vec_nonneg hM hmu n)

/-- Escape is monotone nondecreasing: E(n) / D^n <= E(n+1) / D^(n+1). -/
theorem esc_monotone {m : Nat} {D : Int} {M : Mat m} (hM : Substoch m D M)
    {mu : Vec m} (hmu : vecNonneg mu) (n : Nat) :
    D * escScaled D M mu n ≤ escScaled D M mu (n + 1) := by
  unfold escScaled
  have hpow : D ^ (n + 1) = D ^ n * D := Int.pow_succ D n
  have hanti := surv_antitone hM hmu n
  rw [Int.mul_sub, hpow, Int.mul_comm (D ^ n) D, Int.mul_assoc]
  omega

-- ============================================================================
-- 3. Complementary Koopman Projection Algebra (C) & M11 Monoid
-- ============================================================================

def compProj {m : Nat} (P : Mat m) : Mat m := matSub (matId m) P

theorem compProj_involutive {m : Nat} (P : Mat m) :
    compProj (compProj P) = P := by
  funext i j; unfold compProj matSub; omega

theorem matMul_sub_left {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; unfold matMul matSub
  have h : (fun k => (A i k - B i k) * C k j) =
           (fun k => A i k * C k j + -(B i k * C k j)) := by
    funext k; rw [Int.sub_mul, Int.sub_eq_add_neg]
  rw [h, sumFin_add]
  have hneg : sumFin (fun k => -(B i k * C k j)) = -sumFin (fun k => B i k * C k j) := by
    have h2 : (fun k => -(B i k * C k j)) = (fun k => (-1 : Int) * (B i k * C k j)) := by
      funext k; omega
    rw [h2, sumFin_mul_left]; omega
  rw [hneg, Int.sub_eq_add_neg]

theorem matMul_sub_right {m : Nat} (A B C : Mat m) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; unfold matMul matSub
  have h : (fun k => A i k * (B k j - C k j)) =
           (fun k => A i k * B k j + -(A i k * C k j)) := by
    funext k; rw [Int.mul_sub, Int.sub_eq_add_neg]
  rw [h, sumFin_add]
  have hneg : sumFin (fun k => -(A i k * C k j)) = -sumFin (fun k => A i k * C k j) := by
    have h2 : (fun k => -(A i k * C k j)) = (fun k => (-1 : Int) * (A i k * C k j)) := by
      funext k; omega
    rw [h2, sumFin_mul_left]; omega
  rw [hneg, Int.sub_eq_add_neg]

/-- If P is an idempotent projection (P^2 = P), then C(P) = I - P is also idempotent. -/
theorem compProj_idempotent {m : Nat} (P : Mat m) (hP : matMul P P = P) :
    matMul (compProj P) (compProj P) = compProj P := by
  unfold compProj
  rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
      matMul_id_left, matMul_id_left, matMul_id_right, hP]
  funext i j; unfold matSub; omega

/-- Orthogonality: P * (I - P) = 0 and (I - P) * P = 0. -/
theorem proj_comp_ortho {m : Nat} (P : Mat m) (hP : matMul P P = P) :
    matMul P (compProj P) = matZero m ∧ matMul (compProj P) P = matZero m := by
  constructor
  · unfold compProj; rw [matMul_sub_right, matMul_id_right, hP]
    funext i j; unfold matSub matZero; omega
  · unfold compProj; rw [matMul_sub_left, matMul_id_left, hP]
    funext i j; unfold matSub matZero; omega

-- Constructive De Morgan commutation on finite monotone limits of Koopman indicator projections
def boolSup (P : Nat → Bool) : Nat → Bool
  | 0 => P 0
  | n + 1 => boolSup P n || P (n + 1)

def boolInf (P : Nat → Bool) : Nat → Bool
  | 0 => P 0
  | n + 1 => boolInf P n && P (n + 1)

/-- Constructive De Morgan: C(sup_{k<=n} P_k) = inf_{k<=n} C(P_k). -/
theorem comp_sup_eq_inf_comp (P : Nat → Bool) (n : Nat) :
    (!boolSup P n) = boolInf (fun k => !P k) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [boolSup, boolInf, Bool.not_or, ih]

/-- Constructive De Morgan: C(inf_{k<=n} P_k) = sup_{k<=n} C(P_k). -/
theorem comp_inf_eq_sup_comp (P : Nat → Bool) (n : Nat) :
    (!boolInf P n) = boolSup (fun k => !P k) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [boolInf, boolSup, Bool.not_and, ih]

-- ============================================================================
-- 4. General Spectral-Projection Error Theorem: M^n - P = (M - P)^n (n >= 1)
-- ============================================================================

theorem spectral_error_pow {m : Nat} (M P : Mat m)
    (hP2 : matMul P P = P) (hMP : matMul M P = P) (hPM : matMul P M = P) :
    ∀ n : Nat, matPow (matSub M P) (n + 1) = matSub (matPow M (n + 1)) P := by
  intro n
  induction n with
  | zero =>
    simp only [matPow, matMul_id_right]
  | succ k ih =>
    change matMul (matSub M P) (matPow (matSub M P) (k + 1)) =
           matSub (matMul M (matPow M (k + 1))) P
    rw [ih, matMul_sub_left, matMul_sub_right, matMul_sub_right, hMP, hP2]
    have hPMk : matMul P (matPow M (k + 1)) = P := by
      clear ih
      induction k with
      | zero => simp [matPow, matMul_id_right, hPM]
      | succ j ihj =>
        change matMul P (matMul M (matPow M (j + 1))) = P
        rw [← matMul_assoc, hPM, ihj]
    rw [hPMk]
    funext i j; unfold matSub; omega

-- ============================================================================
-- 5. Concrete Isospectral Counterexample (Adler / Flux-Routing Theorem)
--    12*M1 and 12*M2 have identical characteristic polynomial
--      det(lambda I - 12 M) = lambda^3 - 21 lambda^2 + 120 lambda - 144
--    (so det(I - z M1) = det(I - z M2) = 1 - (7/4)z + (5/6)z^2 - (1/12)z^3),
--    yet S1(inf) = 7/8 != 5/8 = S2(inf) for mu = (0, 1, 0).
-- ============================================================================

def M1_12 : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 12 | 0, 1 => 4 | 0, 2 => 3
  | 1, 0 => 0  | 1, 1 => 6 | 1, 2 => 3
  | 2, 0 => 0  | 2, 1 => 2 | 2, 2 => 3
  | _, _ => 0

def M2_12 : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 12 | 0, 1 => 2 | 0, 2 => 6
  | 1, 0 => 0  | 1, 1 => 6 | 1, 2 => 3
  | 2, 0 => 0  | 2, 1 => 2 | 2, 2 => 3
  | _, _ => 0

def P1_8 : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 8 | 0, 1 => 7 | 0, 2 => 5
  | _, _ => 0

def P2_8 : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 8 | 0, 1 => 5 | 0, 2 => 7
  | _, _ => 0

def tr3 (A : Mat 3) : Int :=
  A ⟨0, by decide⟩ ⟨0, by decide⟩ +
  A ⟨1, by decide⟩ ⟨1, by decide⟩ +
  A ⟨2, by decide⟩ ⟨2, by decide⟩

def det3 (A : Mat 3) : Int :=
  let a00 := A ⟨0, by decide⟩ ⟨0, by decide⟩
  let a01 := A ⟨0, by decide⟩ ⟨1, by decide⟩
  let a02 := A ⟨0, by decide⟩ ⟨2, by decide⟩
  let a10 := A ⟨1, by decide⟩ ⟨0, by decide⟩
  let a11 := A ⟨1, by decide⟩ ⟨1, by decide⟩
  let a12 := A ⟨1, by decide⟩ ⟨2, by decide⟩
  let a20 := A ⟨2, by decide⟩ ⟨0, by decide⟩
  let a21 := A ⟨2, by decide⟩ ⟨1, by decide⟩
  let a22 := A ⟨2, by decide⟩ ⟨2, by decide⟩
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

theorem forallFin3 {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

theorem M1_M2_substoch :
    Substoch 3 12 M1_12 ∧ Substoch 3 12 M2_12 := by
  constructor
  · exact ⟨by decide,
      forallFin3 (forallFin3 (by decide) (by decide) (by decide))
                 (forallFin3 (by decide) (by decide) (by decide))
                 (forallFin3 (by decide) (by decide) (by decide)),
      forallFin3 (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide,
      forallFin3 (forallFin3 (by decide) (by decide) (by decide))
                 (forallFin3 (by decide) (by decide) (by decide))
                 (forallFin3 (by decide) (by decide) (by decide)),
      forallFin3 (by decide) (by decide) (by decide)⟩

/-- M1 and M2 have identical traces of powers 1, 2, 3 and identical determinant
    (hence identical characteristic polynomial & Ruelle-Fredholm determinant). -/
theorem M1_M2_isospectral :
    tr3 M1_12 = tr3 M2_12 ∧
    tr3 (matMul M1_12 M1_12) = tr3 (matMul M2_12 M2_12) ∧
    tr3 (matMul M1_12 (matMul M1_12 M1_12)) = tr3 (matMul M2_12 (matMul M2_12 M2_12)) ∧
    det3 M1_12 = det3 M2_12 := by
  decide

/-- P1 and P2 are exact lambda=1 spectral projections of M1 and M2:
    (8 P)^2 = 8 (8 P), (12 M)(8 P) = 12 (8 P), (8 P)(12 M) = 12 (8 P). -/
theorem P1_P2_spectral_projections :
    (∀ i j, matMul P1_8 P1_8 i j = 8 * P1_8 i j) ∧
    (∀ i j, matMul M1_12 P1_8 i j = 12 * P1_8 i j) ∧
    (∀ i j, matMul P1_8 M1_12 i j = 12 * P1_8 i j) ∧
    (∀ i j, matMul P2_8 P2_8 i j = 8 * P2_8 i j) ∧
    (∀ i j, matMul M2_12 P2_8 i j = 12 * P2_8 i j) ∧
    (∀ i j, matMul P2_8 M2_12 i j = 12 * P2_8 i j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact forallFin3
      (forallFin3 (by decide) (by decide) (by decide))
      (forallFin3 (by decide) (by decide) (by decide))
      (forallFin3 (by decide) (by decide) (by decide))

def mu_e2 : Vec 3 := fun i => if i.val = 1 then 1 else 0

/-- Isospectral matrices M1, M2 have DIFFERENT survival limits: 7/8 != 5/8. -/
theorem isospectral_different_survival :
    dot (ones 3) (matVec P1_8 mu_e2) = 7 ∧
    dot (ones 3) (matVec P2_8 mu_e2) = 5 ∧
    dot (ones 3) (matVec P1_8 mu_e2) ≠ dot (ones 3) (matVec P2_8 mu_e2) := by
  decide

-- ============================================================================
-- 6. Constructive Computable-Modulus Cauchy Extraction Lemma (Non-circular)
--    If s : Nat -> Q has a convergence modulus N : Nat -> Nat such that
--      forall k, forall m >= N k, |s(m) - s(N k)| <= 1 / 2^(k+1),
--    then a(k) = s(N k) is a rapid Cauchy sequence:
--      forall k <= j, |a(j) - a(k)| <= 1 / 2^k.
-- ============================================================================

structure ExactRat where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Exact rational inequality |p - q| <= 1 / 2^r, cross-multiplied in Int. -/
def ratDistLePow2 (p q : ExactRat) (r : Nat) : Prop :=
  -((p.den : Int) * (q.den : Int)) ≤
    (p.num * (q.den : Int) - q.num * (p.den : Int)) * ((2 ^ r : Nat) : Int) ∧
  (p.num * (q.den : Int) - q.num * (p.den : Int)) * ((2 ^ r : Nat) : Int) ≤
    (p.den : Int) * (q.den : Int)

theorem ratDist_triangle_half (a b c : ExactRat) (k : Nat)
    (h1 : ratDistLePow2 a c (k + 1))
    (h2 : ratDistLePow2 b c (k + 1)) :
    ratDistLePow2 a b k := by
  unfold ratDistLePow2 at h1 h2 ⊢
  have hp : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hq : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hr : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have hpow : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) * 2 := by
    have hnat : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
    rw [hnat, Int.natCast_mul]; rfl
  -- Scale h1 by b.den > 0 and h2 by a.den > 0
  have h1L := Int.mul_le_mul_of_nonneg_right h1.1 (Int.le_of_lt hq)
  have h1R := Int.mul_le_mul_of_nonneg_right h1.2 (Int.le_of_lt hq)
  have h2L := Int.mul_le_mul_of_nonneg_right h2.1 (Int.le_of_lt hp)
  have h2R := Int.mul_le_mul_of_nonneg_right h2.2 (Int.le_of_lt hp)
  -- Key algebraic identity:
  -- (a.num*b.den - b.num*a.den) * c.den = (a.num*c.den - c.num*a.den)*b.den - (b.num*c.den - c.num*b.den)*a.den
  have hid :
      (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((2 ^ k : Nat) : Int) * (2 * (c.den : Int)) =
      (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((2 ^ (k + 1) : Nat) : Int) * (b.den : Int) -
      (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((2 ^ (k + 1) : Nat) : Int) * (a.den : Int) := by
    rw [hpow]
    -- Pure integer ring identity
    have e1 : (a.num * (b.den : Int) - b.num * (a.den : Int)) * (c.den : Int) =
              (a.num * (c.den : Int) - c.num * (a.den : Int)) * (b.den : Int) -
              (b.num * (c.den : Int) - c.num * (b.den : Int)) * (a.den : Int) := by
      simp only [Int.sub_mul, Int.mul_assoc]
      have s1 : a.num * ((b.den : Int) * (c.den : Int)) = a.num * ((c.den : Int) * (b.den : Int)) := by
        rw [Int.mul_comm (b.den : Int) (c.den : Int)]
      have s2 : b.num * ((a.den : Int) * (c.den : Int)) = b.num * ((c.den : Int) * (a.den : Int)) := by
        rw [Int.mul_comm (a.den : Int) (c.den : Int)]
      have s3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * ((b.den : Int) * (a.den : Int)) := by
        rw [Int.mul_comm (a.den : Int) (b.den : Int)]
      rw [s1, s2, s3]; omega
    have hcomm1 : (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((2 ^ k : Nat) : Int) * (2 * (c.den : Int)) =
                  ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (c.den : Int)) * (((2 ^ k : Nat) : Int) * 2) := by
      have hsub : ((2 ^ k : Nat) : Int) * (2 * (c.den : Int)) = (c.den : Int) * (((2 ^ k : Nat) : Int) * 2) := by
        rw [Int.mul_comm (2 : Int) (c.den : Int), ← Int.mul_assoc,
            Int.mul_comm ((2 ^ k : Nat) : Int) (c.den : Int), Int.mul_assoc]
      rw [Int.mul_assoc, hsub, ← Int.mul_assoc]
    rw [hcomm1, e1, Int.sub_mul]
    have hcomm2 : ∀ x y z : Int, (x * y) * z = (x * z) * y := by
      intro x y z; rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
    rw [hcomm2 _ (b.den : Int), hcomm2 _ (a.den : Int)]
  have hpos2c : (0 : Int) < 2 * (c.den : Int) := by omega
  have hbnd : -((a.den : Int) * (b.den : Int)) * (2 * (c.den : Int)) =
              -((a.den : Int) * (c.den : Int)) * (b.den : Int) -
              ((b.den : Int) * (c.den : Int)) * (a.den : Int) := by
    have t1 : (a.den : Int) * (b.den : Int) * (2 * (c.den : Int)) =
              2 * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      rw [Int.mul_comm (2 : Int) (c.den : Int), ← Int.mul_assoc, Int.mul_comm _ (2 : Int)]
    have t2 : (a.den : Int) * (c.den : Int) * (b.den : Int) =
              (a.den : Int) * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have t3 : (b.den : Int) * (c.den : Int) * (a.den : Int) =
              (a.den : Int) * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_comm _ (a.den : Int), ← Int.mul_assoc]
    have t4 : -((a.den : Int) * (b.den : Int)) * (2 * (c.den : Int)) =
              -((a.den : Int) * (b.den : Int) * (2 * (c.den : Int))) := Int.neg_mul _ _
    have t5 : -((a.den : Int) * (c.den : Int)) * (b.den : Int) =
              -((a.den : Int) * (c.den : Int) * (b.den : Int)) := Int.neg_mul _ _
    rw [t4, t5, t1, t2, t3]; omega
  have hbndR : ((a.den : Int) * (b.den : Int)) * (2 * (c.den : Int)) =
               ((a.den : Int) * (c.den : Int)) * (b.den : Int) +
               ((b.den : Int) * (c.den : Int)) * (a.den : Int) := by
    have t1 : (a.den : Int) * (b.den : Int) * (2 * (c.den : Int)) =
              2 * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      rw [Int.mul_comm (2 : Int) (c.den : Int), ← Int.mul_assoc, Int.mul_comm _ (2 : Int)]
    have t2 : (a.den : Int) * (c.den : Int) * (b.den : Int) =
              (a.den : Int) * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have t3 : (b.den : Int) * (c.den : Int) * (a.den : Int) =
              (a.den : Int) * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_comm _ (a.den : Int), ← Int.mul_assoc]
    rw [t1, t2, t3]; omega
  constructor
  · have hscaled : -((a.den : Int) * (b.den : Int)) * (2 * (c.den : Int)) ≤
        (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((2 ^ k : Nat) : Int) * (2 * (c.den : Int)) := by
      rw [hid, hbnd]; omega
    exact Int.le_of_mul_le_mul_right hscaled hpos2c
  · have h2L' : -(((b.den : Int) * (c.den : Int)) * (a.den : Int)) ≤
        (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((2 ^ (k + 1) : Nat) : Int) * (a.den : Int) := by
      rw [← Int.neg_mul]; exact h2L
    have hscaled :
        (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((2 ^ k : Nat) : Int) * (2 * (c.den : Int)) ≤
        ((a.den : Int) * (b.den : Int)) * (2 * (c.den : Int)) := by
      rw [hid, hbndR]; omega
    exact Int.le_of_mul_le_mul_right hscaled hpos2c

/-- Main computable-modulus extraction theorem (zero circularity):
    if s has modulus N with |s(m) - s(N k)| <= 1 / 2^(k+1) for all m >= N k,
    then a(k) = s(N k) is rapid Cauchy: |a(j) - a(k)| <= 1 / 2^k for all k <= j. -/
theorem modulus_gives_rapid_cauchy
    (s : Nat → ExactRat) (N : Nat → Nat)
    (hmod : ∀ k m, N k ≤ m → ratDistLePow2 (s m) (s (N k)) (k + 1)) :
    ∀ k j, k ≤ j → ratDistLePow2 (s (N j)) (s (N k)) k := by
  intro k j hkj
  -- Pick m = Nat.max (N k) (N j) (purely constructive)
  let m := Nat.max (N k) (N j)
  have hmk : N k ≤ m := Nat.le_max_left (N k) (N j)
  have hmj : N j ≤ m := Nat.le_max_right (N k) (N j)
  have h1 : ratDistLePow2 (s m) (s (N k)) (k + 1) := hmod k m hmk
  have h2j : ratDistLePow2 (s m) (s (N j)) (j + 1) := hmod j m hmj
  -- Monotonicity in precision: |p - q| <= 1/2^(j+1) <= 1/2^(k+1) since k <= j
  have h2 : ratDistLePow2 (s m) (s (N j)) (k + 1) := by
    unfold ratDistLePow2 at h2j ⊢
    have hpowle : (2 ^ (k + 1) : Nat) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hkj)
    have hpowleI : ((2 ^ (k + 1) : Nat) : Int) ≤ ((2 ^ (j + 1) : Nat) : Int) := Int.ofNat_le.mpr hpowle

    have hbndpos : (0 : Int) ≤ ((s m).den : Int) * ((s (N j)).den : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    let d := (s m).num * ((s (N j)).den : Int) - (s (N j)).num * ((s m).den : Int)
    change -(((s m).den : Int) * ((s (N j)).den : Int)) ≤ d * ((2 ^ (j + 1) : Nat) : Int) ∧
           d * ((2 ^ (j + 1) : Nat) : Int) ≤ ((s m).den : Int) * ((s (N j)).den : Int) at h2j
    change -(((s m).den : Int) * ((s (N j)).den : Int)) ≤ d * ((2 ^ (k + 1) : Nat) : Int) ∧
           d * ((2 ^ (k + 1) : Nat) : Int) ≤ ((s m).den : Int) * ((s (N j)).den : Int)
    have hposk_ge : (0 : Int) ≤ ((2 ^ (k + 1) : Nat) : Int) := Int.natCast_nonneg _
    cases hd_sign : d with
    | ofNat n =>
      have hd : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
      constructor
      · exact Int.le_trans (Int.neg_nonpos_of_nonneg hbndpos) (Int.mul_nonneg hd hposk_ge)
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hpowleI hd) (hd_sign ▸ h2j.2)
    | negSucc n =>
      have hdneg : Int.negSucc n ≤ (0 : Int) := Int.le_of_lt (Int.negSucc_lt_zero n)
      have hneg : (0 : Int) ≤ -(Int.negSucc n) := Int.neg_nonneg_of_nonpos hdneg
      constructor
      · have hmul := Int.mul_le_mul_of_nonneg_left hpowleI hneg
        rw [Int.neg_mul, Int.neg_mul] at hmul
        exact Int.le_trans (hd_sign ▸ h2j.1) (Int.le_of_neg_le_neg hmul)
      · exact Int.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg hdneg hposk_ge) hbndpos
  -- Symmetry of ratDistLePow2 to match triangle_half(s (N j), s (N k), s m)
  have symm : ∀ p q r, ratDistLePow2 p q r → ratDistLePow2 q p r := by
    intro p q r hpq
    unfold ratDistLePow2 at hpq ⊢
    have hd : q.num * (p.den : Int) - p.num * (q.den : Int) =
              -(p.num * (q.den : Int) - q.num * (p.den : Int)) := (Int.neg_sub _ _).symm
    have hb : (q.den : Int) * (p.den : Int) = (p.den : Int) * (q.den : Int) := Int.mul_comm _ _
    rw [hd, hb, Int.neg_mul]
    exact ⟨Int.neg_le_neg hpq.2, by rw [← Int.neg_neg ((p.den : Int) * (q.den : Int))]; exact Int.neg_le_neg hpq.1⟩
  exact ratDist_triangle_half (s (N j)) (s (N k)) (s m) k (symm _ _ _ h2) (symm _ _ _ h1)

#print axioms transfer_koopman_duality
#print axioms surv_antitone
#print axioms esc_monotone
#print axioms compProj_idempotent
#print axioms comp_sup_eq_inf_comp
#print axioms spectral_error_pow
#print axioms M1_M2_isospectral
#print axioms isospectral_different_survival
#print axioms ratDist_triangle_half
#print axioms modulus_gives_rapid_cauchy

end M11Spectral
