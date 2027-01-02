/-
  MacMahonPQ.lean
  All-coefficients formal proofs in core Lean 4.34.1 (no Mathlib, no imports, zero sorry)
  for untwisted MacMahon M(q), bivariate Sigma_k(x; q), Euler's P(q), and the q-shift Ore algebra.
-/

namespace MacMahonPQ

-- ============================================================================
-- 1. Bivariate Formal Series over Int and the q-Shift Ore Algebra Z[[x,q]]
-- ============================================================================

abbrev BivSeries := Nat -> Nat -> Int

def S_xq (f : BivSeries) : BivSeries :=
  fun m N => if N >= m then f m (N - m) else 0

def M_x (f : BivSeries) : BivSeries :=
  fun m N => if m >= 1 then f (m - 1) N else 0

def M_q (f : BivSeries) : BivSeries :=
  fun m N => if N >= 1 then f m (N - 1) else 0

def theta_x (f : BivSeries) : BivSeries :=
  fun m N => (Int.ofNat m) * f m N

def theta_q (f : BivSeries) : BivSeries :=
  fun m N => (Int.ofNat N) * f m N

def delta_xq (f : BivSeries) : BivSeries :=
  fun m N => S_xq f m N - f m N

-- Theorem 1: Fundamental q-shift Ore commutation relation S_{x,q} M_x = M_q M_x S_{x,q}
theorem ore_comm_Sx_Mx (f : BivSeries) (m N : Nat) :
    S_xq (M_x f) m N = M_q (M_x (S_xq f)) m N := by
  unfold S_xq M_x M_q
  cases m with
  | zero => simp
  | succ m' =>
    cases N with
    | zero => simp
    | succ N' =>
      have h1 : (Nat.succ N' >= Nat.succ m') <-> (N' >= m') :=
        ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩
      if h : N' >= m' then
        have h2 : Nat.succ N' >= Nat.succ m' := h1.mpr h
        simp [h, h2, Nat.succ_sub_succ]
      else
        have h2 : ¬ (Nat.succ N' >= Nat.succ m') := fun hc => h (h1.mp hc)
        simp [h, h2]

-- Theorem 2: [theta_x, S_{x,q}] = 0 on all bivariate series
theorem comm_thetax_Sxq (f : BivSeries) (m N : Nat) :
    theta_x (S_xq f) m N = S_xq (theta_x f) m N := by
  unfold theta_x S_xq
  if h : N >= m then simp [h] else simp [h]

-- Theorem 3: [theta_q, S_{x,q}] = S_{x,q} theta_x on all bivariate series
theorem comm_thetaq_Sxq (f : BivSeries) (m N : Nat) :
    theta_q (S_xq f) m N = S_xq (theta_q f) m N + S_xq (theta_x f) m N := by
  unfold theta_q theta_x S_xq
  if h : N >= m then
    simp [h]
    have hadd : (N - m) + m = N := Nat.sub_add_cancel h
    have hcast : ((N - m : Nat) : Int) + (m : Int) = (N : Int) := by omega
    rw [← Int.add_mul, hcast]
  else
    simp [h]

-- ============================================================================
-- 2. Bivariate Divisor Sums Sigma_k(x; q) and All-Coefficients q-Difference Proofs
-- ============================================================================

def SigmaBiv (k : Nat) : BivSeries :=
  fun m N =>
    if m >= 1 && N >= 1 && N % m == 0 then
      Int.ofNat ((N / m) ^ k)
    else
      0

def geom (j : Nat) : BivSeries :=
  fun m N => if m >= 1 && N == j * m then 1 else 0

private theorem mod_sub_self (m N : Nat) (h : N >= m) : (N - m) % m = N % m := by
  have h1 : N = (N - m) + m := (Nat.sub_add_cancel h).symm
  conv => rhs; rw [h1]
  rw [Nat.add_mod_right]

private theorem sigmaBiv_mul (k m n : Nat) (hm : m >= 1) :
    SigmaBiv k m (n * m) = if n >= 1 then Int.ofNat (n ^ k) else 0 := by
  unfold SigmaBiv
  have hm0 : m > 0 := hm
  cases n with
  | zero => simp
  | succ n' =>
    have hpos : (n' + 1) * m >= 1 :=
      Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n')) hm
    have hmod : ((n' + 1) * m) % m = 0 := Nat.mul_mod_left (n' + 1) m
    have hdiv : ((n' + 1) * m) / m = n' + 1 := Nat.mul_div_cancel (n' + 1) hm0
    simp [hm, hpos, hmod, hdiv]

private theorem sigmaBiv_zero_of_not_dvd (k m N : Nat) (h : m = 0 ∨ N % m ≠ 0) :
    SigmaBiv k m N = 0 := by
  unfold SigmaBiv
  cases h with
  | inl hm0 => subst hm0; simp
  | inr hnd => simp [hnd]

private theorem S_xq_sigmaBiv_not_dvd (k m N : Nat) (h : m = 0 ∨ N % m ≠ 0) :
    S_xq (SigmaBiv k) m N = 0 := by
  unfold S_xq
  if hge : N >= m then
    simp [hge]
    apply sigmaBiv_zero_of_not_dvd
    cases h with
    | inl hm0 => exact Or.inl hm0
    | inr hnd => right; rw [mod_sub_self m N hge]; exact hnd
  else
    simp [hge]

private theorem S_xq2_sigmaBiv_not_dvd (k m N : Nat) (h : m = 0 ∨ N % m ≠ 0) :
    S_xq (S_xq (SigmaBiv k)) m N = 0 := by
  have hstep : ∀ x, m = 0 ∨ x % m ≠ 0 -> S_xq (SigmaBiv k) m x = 0 :=
    fun x hx => S_xq_sigmaBiv_not_dvd k m x hx
  unfold S_xq
  if hge : N >= m then
    simp only [hge, ↓reduceIte]
    exact hstep (N - m) (match h with
      | Or.inl hm0 => Or.inl hm0
      | Or.inr hnd => Or.inr (by rw [mod_sub_self m N hge]; exact hnd))
  else
    simp [hge]

private theorem S_xq3_sigmaBiv_not_dvd (k m N : Nat) (h : m = 0 ∨ N % m ≠ 0) :
    S_xq (S_xq (S_xq (SigmaBiv k))) m N = 0 := by
  have hstep : ∀ x, m = 0 ∨ x % m ≠ 0 -> S_xq (S_xq (SigmaBiv k)) m x = 0 :=
    fun x hx => S_xq2_sigmaBiv_not_dvd k m x hx
  unfold S_xq
  if hge : N >= m then
    simp only [hge, ↓reduceIte]
    exact hstep (N - m) (match h with
      | Or.inl hm0 => Or.inl hm0
      | Or.inr hnd => Or.inr (by rw [mod_sub_self m N hge]; exact hnd))
  else
    simp [hge]

private theorem S_xq_sigmaBiv_mul (k m n : Nat) (hm : m >= 1) :
    S_xq (SigmaBiv k) m (n * m) = if n >= 2 then Int.ofNat ((n - 1) ^ k) else 0 := by
  unfold S_xq
  cases n with
  | zero =>
    have hge : ¬ (0 >= m) := fun hc => Nat.not_lt_of_ge hc hm
    simp [hge]
  | succ n' =>
    have hge : (n' + 1) * m >= m := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le n'))
    have hsub : (n' + 1) * m - m = n' * m := by rw [Nat.succ_mul, Nat.add_sub_cancel]
    simp [hge, hsub]
    rw [sigmaBiv_mul k m n' hm]
    cases n' with
    | zero => simp
    | succ n'' => simp

private theorem S_xq2_sigmaBiv_mul (k m n : Nat) (hm : m >= 1) :
    S_xq (S_xq (SigmaBiv k)) m (n * m) = if n >= 3 then Int.ofNat ((n - 2) ^ k) else 0 := by
  unfold S_xq
  cases n with
  | zero =>
    have hge : ¬ (0 >= m) := fun hc => Nat.not_lt_of_ge hc hm
    simp [hge]
  | succ n' =>
    have hge1 : (n' + 1) * m >= m := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le n'))
    have hsub1 : (n' + 1) * m - m = n' * m := by rw [Nat.succ_mul, Nat.add_sub_cancel]
    simp [hge1, hsub1]
    cases n' with
    | zero =>
      have hge2 : ¬ (0 >= m) := fun hc => Nat.not_lt_of_ge hc hm
      simp [hge2]
    | succ n'' =>
      have hge2 : (n'' + 1) * m >= m := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le n''))
      have hsub2 : (n'' + 1) * m - m = n'' * m := by rw [Nat.succ_mul, Nat.add_sub_cancel]
      simp [hge2, hsub2]
      rw [sigmaBiv_mul k m n'' hm]
      cases n'' with
      | zero => simp
      | succ n''' => simp

private theorem S_xq3_sigmaBiv_mul (k m n : Nat) (hm : m >= 1) :
    S_xq (S_xq (S_xq (SigmaBiv k))) m (n * m) = if n >= 4 then Int.ofNat ((n - 3) ^ k) else 0 := by
  unfold S_xq
  cases n with
  | zero =>
    have hge : ¬ (0 >= m) := fun hc => Nat.not_lt_of_ge hc hm
    simp [hge]
  | succ n1 =>
    have hge1 : (n1 + 1) * m >= m := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le n1))
    have hsub1 : (n1 + 1) * m - m = n1 * m := by rw [Nat.succ_mul, Nat.add_sub_cancel]
    simp [hge1, hsub1]
    cases n1 with
    | zero =>
      have hge : ¬ (0 >= m) := fun hc => Nat.not_lt_of_ge hc hm
      simp [hge]
    | succ n2 =>
      have hge2 : (n2 + 1) * m >= m := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le n2))
      have hsub2 : (n2 + 1) * m - m = n2 * m := by rw [Nat.succ_mul, Nat.add_sub_cancel]
      simp [hge2, hsub2]
      cases n2 with
      | zero =>
        have hge : ¬ (0 >= m) := fun hc => Nat.not_lt_of_ge hc hm
        simp [hge]
      | succ n3 =>
        have hge3 : (n3 + 1) * m >= m := by
          simpa [Nat.one_mul] using Nat.mul_le_mul_right m (Nat.succ_le_succ (Nat.zero_le n3))
        have hsub3 : (n3 + 1) * m - m = n3 * m := by rw [Nat.succ_mul, Nat.add_sub_cancel]
        simp [hge3, hsub3]
        rw [sigmaBiv_mul k m n3 hm]
        cases n3 with
        | zero => simp
        | succ n4 => simp

private theorem delta3_expand (f : BivSeries) (m N : Nat) :
    delta_xq (delta_xq (delta_xq f)) m N =
      S_xq (S_xq (S_xq f)) m N
      - 3 * S_xq (S_xq f) m N
      + 3 * S_xq f m N
      - f m N := by
  unfold delta_xq S_xq
  if h1 : N >= m then
    simp only [h1, ↓reduceIte]
    if h2 : N - m >= m then
      simp only [h2, ↓reduceIte]
      if h3 : N - m - m >= m then
        simp only [h3, ↓reduceIte]; omega
      else
        simp only [h3, ↓reduceIte]; omega
    else
      simp only [h2, ↓reduceIte]; omega
  else
    simp only [h1, ↓reduceIte]; omega

private theorem delta2_expand (f : BivSeries) (m N : Nat) :
    delta_xq (delta_xq f) m N = S_xq (S_xq f) m N - 2 * S_xq f m N + f m N := by
  unfold delta_xq S_xq
  if h1 : N >= m then
    simp only [h1, ↓reduceIte]
    if h2 : N - m >= m then
      simp only [h2, ↓reduceIte]; omega
    else
      simp only [h2, ↓reduceIte]; omega
  else
    simp only [h1, ↓reduceIte]; omega

private theorem eq_div_mul_of_mod_zero (m N : Nat) (h : N % m = 0) : N = (N / m) * m := by
  have h1 := Nat.div_add_mod N m
  rw [h, Nat.add_zero, Nat.mul_comm] at h1
  exact h1.symm

private theorem geom_zero_of_not_dvd (j m N : Nat) (h : m = 0 ∨ N % m ≠ 0) :
    geom j m N = 0 := by
  unfold geom
  cases h with
  | inl hm0 => subst hm0; simp
  | inr hnd =>
    if heq : N = j * m then
      rw [heq, Nat.mul_mod_left] at hnd
      exact False.elim (hnd rfl)
    else
      simp [heq]

private theorem geom_mul (j m n : Nat) (hm : m >= 1) :
    geom j m (n * m) = if n = j then 1 else 0 := by
  unfold geom
  have hm0 : m > 0 := hm
  have hiff : (n * m = j * m) <-> (n = j) :=
    ⟨Nat.eq_of_mul_eq_mul_right hm0, fun h => by rw [h]⟩
  if hnj : n = j then
    simp [hm, hnj]
  else
    have h1 : ¬ (n * m = j * m) := fun hc => hnj (hiff.mp hc)
    simp [hm, hnj, h1]

-- Theorem 4 (k = 0): (S_{x,q} - 1) Sigma_0(x; q) = - xq / (1 - xq) for ALL (m, N)
theorem sigma0_qdiff (m N : Nat) :
    delta_xq (SigmaBiv 0) m N = -(geom 1 m N) := by
  if hm : m >= 1 then
    if hmod : N % m = 0 then
      have hN : N = (N / m) * m := eq_div_mul_of_mod_zero m N hmod
      rw [hN]
      unfold delta_xq
      rw [S_xq_sigmaBiv_mul 0 m (N / m) hm, sigmaBiv_mul 0 m (N / m) hm, geom_mul 1 m (N / m) hm]
      cases (N / m) with
      | zero => simp
      | succ n1 =>
        cases n1 with
        | zero => simp
        | succ n2 => simp
    else
      have hnd : m = 0 ∨ N % m ≠ 0 := Or.inr hmod
      unfold delta_xq
      rw [S_xq_sigmaBiv_not_dvd 0 m N hnd, sigmaBiv_zero_of_not_dvd 0 m N hnd, geom_zero_of_not_dvd 1 m N hnd]
      simp
  else
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    have hnd : m = 0 ∨ N % m ≠ 0 := Or.inl hm0
    unfold delta_xq
    rw [S_xq_sigmaBiv_not_dvd 0 m N hnd, sigmaBiv_zero_of_not_dvd 0 m N hnd, geom_zero_of_not_dvd 1 m N hnd]
    simp

-- Theorem 5 (k = 1, Euler P(q) log-deriv): (S_{x,q} - 1)^2 Sigma_1(x; q) = xq / (1 - xq) for ALL (m, N)
theorem sigma1_qdiff (m N : Nat) :
    delta_xq (delta_xq (SigmaBiv 1)) m N = geom 1 m N := by
  rw [delta2_expand]
  if hm : m >= 1 then
    if hmod : N % m = 0 then
      have hN : N = (N / m) * m := eq_div_mul_of_mod_zero m N hmod
      rw [hN]
      rw [S_xq2_sigmaBiv_mul 1 m (N / m) hm, S_xq_sigmaBiv_mul 1 m (N / m) hm,
          sigmaBiv_mul 1 m (N / m) hm, geom_mul 1 m (N / m) hm]
      cases (N / m) with
      | zero => simp
      | succ n1 =>
        cases n1 with
        | zero => simp
        | succ n2 =>
          cases n2 with
          | zero => simp
          | succ n3 => simp; omega
    else
      have hnd : m = 0 ∨ N % m ≠ 0 := Or.inr hmod
      rw [S_xq2_sigmaBiv_not_dvd 1 m N hnd, S_xq_sigmaBiv_not_dvd 1 m N hnd,
          sigmaBiv_zero_of_not_dvd 1 m N hnd, geom_zero_of_not_dvd 1 m N hnd]
      simp
  else
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    have hnd : m = 0 ∨ N % m ≠ 0 := Or.inl hm0
    rw [S_xq2_sigmaBiv_not_dvd 1 m N hnd, S_xq_sigmaBiv_not_dvd 1 m N hnd,
        sigmaBiv_zero_of_not_dvd 1 m N hnd, geom_zero_of_not_dvd 1 m N hnd]
    simp

-- Arithmetic lemma for k = 2 third difference: (k+1)^2 - 3(k+2)^2 + 3(k+3)^2 - (k+4)^2 = 0
private theorem diff3_sq (k : Nat) :
    (((k + 1) ^ 2 : Nat) : Int) - 3 * (((k + 2) ^ 2 : Nat) : Int)
      + 3 * (((k + 3) ^ 2 : Nat) : Int) - (((k + 4) ^ 2 : Nat) : Int) = 0 := by
  have h1 : (k + 1) ^ 2 + 3 * (k + 3) ^ 2 = 3 * (k + 2) ^ 2 + (k + 4) ^ 2 := by
    simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul]
    omega
  omega

-- Theorem 6 (k = 2, UNTWISTED MACMAHON log-deriv):
-- (S_{x,q} - 1)^3 Sigma_2(x; q) = - xq/(1 - xq) - xq^2/(1 - xq^2) for ALL (m, N)
theorem sigma2_macmahon_qdiff (m N : Nat) :
    delta_xq (delta_xq (delta_xq (SigmaBiv 2))) m N = -(geom 1 m N) - (geom 2 m N) := by
  rw [delta3_expand]
  if hm : m >= 1 then
    if hmod : N % m = 0 then
      have hN : N = (N / m) * m := eq_div_mul_of_mod_zero m N hmod
      rw [hN]
      rw [S_xq3_sigmaBiv_mul 2 m (N / m) hm, S_xq2_sigmaBiv_mul 2 m (N / m) hm,
          S_xq_sigmaBiv_mul 2 m (N / m) hm, sigmaBiv_mul 2 m (N / m) hm,
          geom_mul 1 m (N / m) hm, geom_mul 2 m (N / m) hm]
      cases (N / m) with
      | zero => simp
      | succ n1 =>
        cases n1 with
        | zero => simp
        | succ n2 =>
          cases n2 with
          | zero => simp
          | succ n3 =>
            cases n3 with
            | zero => simp
            | succ n4 =>
              simp
              exact diff3_sq n4
    else
      have hnd : m = 0 ∨ N % m ≠ 0 := Or.inr hmod
      rw [S_xq3_sigmaBiv_not_dvd 2 m N hnd, S_xq2_sigmaBiv_not_dvd 2 m N hnd,
          S_xq_sigmaBiv_not_dvd 2 m N hnd, sigmaBiv_zero_of_not_dvd 2 m N hnd,
          geom_zero_of_not_dvd 1 m N hnd, geom_zero_of_not_dvd 2 m N hnd]
      simp
  else
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    have hnd : m = 0 ∨ N % m ≠ 0 := Or.inl hm0
    rw [S_xq3_sigmaBiv_not_dvd 2 m N hnd, S_xq2_sigmaBiv_not_dvd 2 m N hnd,
        S_xq_sigmaBiv_not_dvd 2 m N hnd, sigmaBiv_zero_of_not_dvd 2 m N hnd,
        geom_zero_of_not_dvd 1 m N hnd, geom_zero_of_not_dvd 2 m N hnd]
    simp

-- ============================================================================
-- 3. Conservation Law: theta_x (Sigma_{k+1}) = theta_q (Sigma_k) for ALL k, m, N
-- ============================================================================

theorem conservation_law_sigma (k m N : Nat) :
    theta_x (SigmaBiv (k + 1)) m N = theta_q (SigmaBiv k) m N := by
  unfold theta_x theta_q SigmaBiv
  if hm : m >= 1 then
    if hN : N >= 1 then
      if hmod : N % m = 0 then
        have hnat : m * (N / m) ^ (k + 1) = N * (N / m) ^ k := by
          have hmul : (N / m) * m = N := (eq_div_mul_of_mod_zero m N hmod).symm
          rw [Nat.pow_succ]
          calc
            m * ((N / m) ^ k * (N / m)) = ((N / m) * m) * (N / m) ^ k := by
              rw [Nat.mul_comm ((N / m) ^ k) (N / m), ← Nat.mul_assoc, Nat.mul_comm m (N / m)]
            _ = N * (N / m) ^ k := by rw [hmul]
        simp only [hm, hN, hmod, decide_true, Bool.and_self, ↓reduceIte, beq_self_eq_true]
        change Int.ofNat m * Int.ofNat ((N / m) ^ (k + 1)) = Int.ofNat N * Int.ofNat ((N / m) ^ k)
        exact congrArg Int.ofNat hnat
      else
        simp [hm, hN, hmod]
    else
      simp [hm, hN]
  else
    simp [hm]

-- ============================================================================
-- 4. Exact Specialization x = 1: Divisor Bijection for ALL k, m, N
-- ============================================================================

theorem specialization_divisor_bijection (k m N : Nat) (hm : m >= 1) (hN : N >= 1) (hdvd : N % m = 0) :
    SigmaBiv k m N = Int.ofNat ((N / m) ^ k) ∧ N % (N / m) = 0 := by
  constructor
  · unfold SigmaBiv; simp [hm, hN, hdvd]
  · have hmul : (N / m) * m = N := (eq_div_mul_of_mod_zero m N hdvd).symm
    have hmod : (m * (N / m)) % (N / m) = 0 := Nat.mul_mod_left m (N / m)
    rw [Nat.mul_comm] at hmod
    rw [hmul] at hmod
    exact hmod

-- ============================================================================
-- 5. Exact chi_{-4} Decomposition of sigma_2(N) for ALL d
-- ============================================================================

def chi_m4 (d : Nat) : Int :=
  if d % 2 == 0 then 0 else if d % 4 == 1 then 1 else -1

theorem chi_m4_divisor_decomp (d : Nat) :
    Int.ofNat (d ^ 2) =
      (if d % 2 == 0 then Int.ofNat (d ^ 2) else 0)
      + chi_m4 d * Int.ofNat (d ^ 2)
      + (if d % 4 == 3 then 2 * Int.ofNat (d ^ 2) else 0) := by
  unfold chi_m4
  if h0 : d % 4 = 0 then
    have h2 : d % 2 = 0 := by omega
    simp [h0, h2]
  else if h1 : d % 4 = 1 then
    have h2 : d % 2 = 1 := by omega
    simp [h1, h2]
  else if h24 : d % 4 = 2 then
    have h2 : d % 2 = 0 := by omega
    simp [h24, h2]
  else
    have h3 : d % 4 = 3 := by omega
    have h2 : d % 2 = 1 := by omega
    simp [h3, h2]
    omega

-- ============================================================================
-- 6. Bilinear q-Algebraic Identity from Order-1 Tower (S_{x,q} M = M / P, S_{x,q} P = (1-qx) P)
-- ============================================================================

theorem bilinear_macmahon_from_tower (M0 M1 M2 P0 P1 a : Int)
    (h1 : M1 * P0 = M0) (h2 : M2 * P1 = M1) (hP : P1 = a * P0) :
    P0 * (M1 * M1) = P0 * (a * M0 * M2) := by
  rw [hP] at h2
  calc
    P0 * (M1 * M1) = (M1 * P0) * M1 := by
      rw [← Int.mul_assoc, Int.mul_comm P0 M1]
    _ = M0 * M1 := by rw [h1]
    _ = M0 * (M2 * (a * P0)) := by rw [← h2]
    _ = M0 * (a * (M2 * P0)) := by
      rw [← Int.mul_assoc M2 a P0, Int.mul_comm M2 a, Int.mul_assoc a M2 P0]
    _ = M0 * ((a * M2) * P0) := by rw [← Int.mul_assoc a M2 P0]
    _ = M0 * (P0 * (a * M2)) := by rw [Int.mul_comm (a * M2) P0]
    _ = (M0 * P0) * (a * M2) := by rw [← Int.mul_assoc]
    _ = (P0 * M0) * (a * M2) := by rw [Int.mul_comm M0 P0]
    _ = P0 * (M0 * (a * M2)) := by rw [Int.mul_assoc]
    _ = P0 * ((M0 * a) * M2) := by rw [← Int.mul_assoc M0 a M2]
    _ = P0 * (a * M0 * M2) := by rw [Int.mul_comm M0 a]

end MacMahonPQ

#print axioms MacMahonPQ.ore_comm_Sx_Mx
#print axioms MacMahonPQ.comm_thetax_Sxq
#print axioms MacMahonPQ.comm_thetaq_Sxq
#print axioms MacMahonPQ.sigma0_qdiff
#print axioms MacMahonPQ.sigma1_qdiff
#print axioms MacMahonPQ.sigma2_macmahon_qdiff
#print axioms MacMahonPQ.conservation_law_sigma
#print axioms MacMahonPQ.specialization_divisor_bijection
#print axioms MacMahonPQ.chi_m4_divisor_decomp
#print axioms MacMahonPQ.bilinear_macmahon_from_tower
