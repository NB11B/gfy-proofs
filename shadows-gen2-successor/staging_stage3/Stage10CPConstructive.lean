import DTBRCore
import Stage9ResolutionEntry
import Stage9PigeonholeCNF
import Stage10DPLLTreeEquiv
import Stage10CuttingPlanesPHP

/-!
# Stage10CPConstructive

Constructive Cutting Planes derivation objects & concrete `divRound` witness
(leaving `Stage10CuttingPlanesPHP.lean` verbatim inside `GLOBAL-MANIFEST-1663.json`,
zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. **Concrete `CPProof.divRound` witness (`cp_divRound_2x_ge_1`):**
     derives `x_0 ≥ 1` from `2·x_0 ≥ 1` via `d = 2, q = 1` (`2 * 0 < 1`)
     directly inside `Stage10CuttingPlanesPHP.CPProof`.
  2. **Term-equivalence CP system `CPProofE Γ I`** (embedding `CPProof` + adding
     `equiv` for cancelling `+x` and `-x` terms), with `cpProofE_sound` and
     `cpE_contradiction_unsat`.
  3. **Constructive `CPProofE (phpCPIneqs n) ⟨[], 1⟩` derivation object for ALL `n : Nat`:**
     folds `CPProofE.add` over all `2n + 1` inequalities of `phpCPIneqs n`,
     cancels `sumTerms = 0` via `equiv`, and hits `sumRHS = (n + 1) - n = 1`!
-/

namespace Stage10CPConstructive

open Stage9ResolutionEntry Stage9PigeonholeCNF Stage10CuttingPlanesPHP

-- =====================================================================
-- 1. Concrete `CPProof.divRound` Witness (`2·x_0 ≥ 1 ⊢ x_0 ≥ 1`)
-- =====================================================================

theorem cp_divRound_2x_ge_1 :
    CPProof [⟨[(0, (2 : Int))], 1⟩] ⟨[(0, (1 : Int))], 1⟩ := by
  have hax : CPProof [⟨[(0, (2 : Int))], 1⟩] ⟨[(0, (2 : Int))], 1⟩ :=
    CPProof.ax _ (by simp)
  have hdiv : ∀ p ∈ ([(0, (2 : Int))] : List (Nat × Int)), Int.ofNat 2 ∣ p.2 := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨1, rfl⟩
  have hround := CPProof.divRound 2 (by decide) ⟨[(0, (2 : Int))], 1⟩ 1 (by decide) hdiv hax
  simpa using hround

/-- Semantic check: any Boolean solution of `2·x_0 ≥ 1` satisfies `x_0 ≥ 1` (`x_0 = true`). -/
theorem divRound_2x_ge_1_forces_true (α : Assignment)
    (h : satIneq α ⟨[(0, (2 : Int))], 1⟩) : α 0 = true := by
  have hs := cp_proof_sound cp_divRound_2x_ge_1 α (by
    intro J hJ; simp only [List.mem_singleton] at hJ; subst hJ; exact h)
  unfold satIneq evalTerms boolToInt at hs
  cases h0 : α 0
  · rw [h0] at hs; simp [evalTerms] at hs
  · rfl

-- =====================================================================
-- 2. Cutting Planes with Term-Cancellation Equivalence (`CPProofE`)
-- =====================================================================

inductive CPProofE (Γ : List LinIneq) : LinIneq → Prop where
  | ax (I : LinIneq) (h : I ∈ Γ) : CPProofE Γ I
  | add (I1 I2 : LinIneq) :
      CPProofE Γ I1 → CPProofE Γ I2 →
      CPProofE Γ ⟨I1.terms ++ I2.terms, I1.rhs + I2.rhs⟩
  | scale (k : Nat) (I : LinIneq) :
      CPProofE Γ I →
      CPProofE Γ ⟨scaleTerms (Int.ofNat k) I.terms, Int.ofNat k * I.rhs⟩
  | divRound (d : Nat) (hd : 0 < d) (I : LinIneq) (q : Int)
      (hq : Int.ofNat d * (q - 1) < I.rhs)
      (hdiv : ∀ p ∈ I.terms, Int.ofNat d ∣ p.2) :
      CPProofE Γ I →
      CPProofE Γ ⟨I.terms.map (fun (v, a) => (v, a / Int.ofNat d)), q⟩
  | weaken (I : LinIneq) (r' : Int) (hle : r' ≤ I.rhs) :
      CPProofE Γ I →
      CPProofE Γ ⟨I.terms, r'⟩
  | equiv (I : LinIneq) (ts' : List (Nat × Int))
      (heq : ∀ α : Assignment, evalTerms α I.terms = evalTerms α ts') :
      CPProofE Γ I →
      CPProofE Γ ⟨ts', I.rhs⟩

theorem CPProof.toCPProofE {Γ : List LinIneq} {I : LinIneq} (hp : CPProof Γ I) :
    CPProofE Γ I := by
  induction hp with
  | ax I h => exact CPProofE.ax I h
  | add I1 I2 _ _ ih1 ih2 => exact CPProofE.add I1 I2 ih1 ih2
  | scale k I _ ih => exact CPProofE.scale k I ih
  | divRound d hd I q hq hdiv _ ih => exact CPProofE.divRound d hd I q hq hdiv ih
  | weaken I r' hle _ ih => exact CPProofE.weaken I r' hle ih

private theorem evalTerms_divE (α : Assignment) (d : Int)
    (ts : List (Nat × Int)) (hdiv : ∀ p ∈ ts, d ∣ p.2) :
    d * evalTerms α (ts.map (fun (v, a) => (v, a / d))) = evalTerms α ts := by
  induction ts with
  | nil => simp [evalTerms]
  | cons p rest ih =>
    rcases p with ⟨v, a⟩
    have ha : d ∣ a := hdiv (v, a) List.mem_cons_self
    have hr : ∀ q ∈ rest, d ∣ q.2 := fun q hq => hdiv q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, evalTerms, Int.mul_add]
    rw [ih hr, ← Int.mul_assoc, Int.mul_ediv_cancel' ha]

theorem cpProofE_sound {Γ : List LinIneq} {I : LinIneq}
    (hp : CPProofE Γ I) (α : Assignment) (hΓ : ∀ J ∈ Γ, satIneq α J) :
    satIneq α I := by
  induction hp with
  | ax J hJ => exact hΓ J hJ
  | add I1 I2 _ _ ih1 ih2 =>
    unfold satIneq at ih1 ih2 ⊢; dsimp only; rw [evalTerms_append]; omega
  | scale k I _ ih =>
    unfold satIneq at ih ⊢; dsimp only; rw [evalTerms_scale]
    exact Int.mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg k)
  | divRound d hd I q hq hdiv _ ih =>
    unfold satIneq at ih ⊢; dsimp only
    have hdp : (0 : Int) < Int.ofNat d := Int.natCast_pos.mpr hd
    have hmul := evalTerms_divE α (Int.ofNat d) I.terms hdiv
    have hle_rhs : I.rhs ≤ evalTerms α I.terms := ih
    rw [← hmul] at hle_rhs
    by_cases hlt : q ≤ evalTerms α (I.terms.map (fun (v, a) => (v, a / Int.ofNat d)))
    · exact hlt
    · have hstep : evalTerms α (I.terms.map (fun (v, a) => (v, a / Int.ofNat d))) ≤ q - 1 := by omega
      have hmul_le := Int.mul_le_mul_of_nonneg_left hstep (Int.le_of_lt hdp)
      omega
  | weaken I r' hle _ ih =>
    unfold satIneq at ih ⊢; dsimp only; omega
  | equiv I ts' heq _ ih =>
    unfold satIneq at ih ⊢; dsimp only; rw [← heq α]; exact ih

theorem cpE_contradiction_unsat {Γ : List LinIneq}
    (hp : CPProofE Γ ⟨[], 1⟩) : ∀ α : Assignment, ¬ (∀ J ∈ Γ, satIneq α J) := by
  intro α hΓ
  have hs := cpProofE_sound hp α hΓ
  simp [satIneq, evalTerms] at hs

-- =====================================================================
-- 3. Constructive `CPProofE (phpCPIneqs n) ⟨[], 1⟩` for ALL `n : Nat`
-- =====================================================================

def sumTerms : List LinIneq → List (Nat × Int)
  | [] => []
  | I :: rest => I.terms ++ sumTerms rest

def sumRHS : List LinIneq → Int
  | [] => 0
  | I :: rest => I.rhs + sumRHS rest

private theorem cpFoldAdd {Γ : List LinIneq} (hzero : CPProofE Γ ⟨[], 0⟩) :
    ∀ (ls : List LinIneq), (∀ I ∈ ls, I ∈ Γ) →
      CPProofE Γ ⟨sumTerms ls, sumRHS ls⟩
  | [], _ => hzero
  | I :: rest, hsub => by
    have hI : CPProofE Γ I := CPProofE.ax I (hsub I List.mem_cons_self)
    have hR : CPProofE Γ ⟨sumTerms rest, sumRHS rest⟩ :=
      cpFoldAdd hzero rest (fun J hJ => hsub J (List.mem_cons_of_mem _ hJ))
    exact CPProofE.add I ⟨sumTerms rest, sumRHS rest⟩ hI hR

private def sRangeInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sRangeInt f m + f m

private theorem eval_sumTerms_map (α : Assignment) (f : Nat → LinIneq) :
    ∀ m : Nat, evalTerms α (sumTerms ((List.range m).map f)) =
               sRangeInt (fun k => evalTerms α (f k).terms) m
  | 0 => rfl
  | m + 1 => by
    have hst : ∀ (xs ys : List LinIneq), sumTerms (xs ++ ys) = sumTerms xs ++ sumTerms ys := by
      intro xs ys; induction xs with
      | nil => rfl
      | cons a ar ih => simp [sumTerms, ih, List.append_assoc]
    rw [List.range_succ, List.map_append, hst, evalTerms_append, eval_sumTerms_map α f m]
    simp [sumTerms, sRangeInt]

private theorem sumRHS_append (xs ys : List LinIneq) :
    sumRHS (xs ++ ys) = sumRHS xs + sumRHS ys := by
  induction xs with
  | nil => simp [sumRHS]
  | cons a ar ih => simp [sumRHS, ih]; omega

private theorem sumRHS_map_const (f : Nat → LinIneq) (c : Int) (hf : ∀ k, (f k).rhs = c) :
    ∀ m : Nat, sumRHS ((List.range m).map f) = Int.ofNat m * c
  | 0 => by simp [sumRHS]
  | m + 1 => by
    rw [List.range_succ, List.map_append, sumRHS_append, sumRHS_map_const f c hf m]
    simp only [List.map_singleton, sumRHS, hf m, Int.add_zero]
    rw [show Int.ofNat (m + 1) = Int.ofNat m + 1 from rfl, Int.add_mul, Int.one_mul]

private theorem sRangeInt_swap (f : Nat → Nat → Int) :
    ∀ (a b : Nat),
      sRangeInt (fun i => sRangeInt (fun j => f i j) b) a =
      sRangeInt (fun j => sRangeInt (fun i => f i j) a) b
  | 0, b => by
    induction b with
    | zero => rfl
    | succ b' ih => simp only [sRangeInt] at ih ⊢; omega
  | a + 1, b => by
    simp only [sRangeInt]
    rw [sRangeInt_swap f a b]
    induction b with
    | zero => simp [sRangeInt]
    | succ b' ih => simp only [sRangeInt]; omega

private theorem eval_map_range (α : Assignment) (f : Nat → Nat) (c : Int) :
    ∀ m : Nat, evalTerms α ((List.range m).map (fun k => (f k, c))) =
               sRangeInt (fun k => c * boolToInt (α (f k))) m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, evalTerms_append, eval_map_range α f c m]
    simp [sRangeInt, evalTerms]

private theorem php_sumTerms_eval_zero (n : Nat) (α : Assignment) :
    evalTerms α (sumTerms (phpCPIneqs n)) = 0 := by
  have hst : ∀ (xs ys : List LinIneq), sumTerms (xs ++ ys) = sumTerms xs ++ sumTerms ys := by
    intro xs ys; induction xs with
    | nil => rfl
    | cons a ar ih => simp [sumTerms, ih, List.append_assoc]
  unfold phpCPIneqs
  rw [hst, evalTerms_append, eval_sumTerms_map, eval_sumTerms_map]
  have hp : sRangeInt (fun i => evalTerms α (pigeonIneq n i).terms) (n + 1) =
            sRangeInt (fun i => sRangeInt (fun j => boolToInt (α (phpVar n i j))) n) (n + 1) := by
    congr 1; funext i
    unfold pigeonIneq; dsimp only
    rw [eval_map_range]; simp [Int.one_mul]
  have hh : sRangeInt (fun j => evalTerms α (holeIneq n j).terms) n =
            sRangeInt (fun j => sRangeInt (fun i => -boolToInt (α (phpVar n i j))) (n + 1)) n := by
    congr 1; funext j
    unfold holeIneq; dsimp only
    rw [eval_map_range]; simp [Int.neg_mul, Int.one_mul]
  rw [hp, hh, sRangeInt_swap (fun i j => boolToInt (α (phpVar n i j))) (n + 1) n]
  have hneg : ∀ (g : Nat → Int) (m : Nat), sRangeInt (fun k => -g k) m = -sRangeInt g m := by
    intro g m; induction m with | zero => rfl | succ m' ih => simp only [sRangeInt, ih]; omega
  have heq : sRangeInt (fun j => sRangeInt (fun i => -boolToInt (α (phpVar n i j))) (n + 1)) n =
             -sRangeInt (fun j => sRangeInt (fun i => boolToInt (α (phpVar n i j))) (n + 1)) n := by
    have : (fun j => sRangeInt (fun i => -boolToInt (α (phpVar n i j))) (n + 1)) =
           (fun j => -sRangeInt (fun i => boolToInt (α (phpVar n i j))) (n + 1)) := by
      funext j; exact hneg _ _
    rw [this]; exact hneg _ _
  omega

private theorem php_sumRHS_eq_one (n : Nat) : sumRHS (phpCPIneqs n) = 1 := by
  unfold phpCPIneqs
  rw [sumRHS_append]
  rw [sumRHS_map_const (pigeonIneq n) 1 (fun _ => rfl) (n + 1)]
  rw [sumRHS_map_const (holeIneq n) (-1) (fun _ => rfl) n]
  have h1 : Int.ofNat (n + 1) = (n : Int) + 1 := rfl
  have h2 : Int.ofNat n = (n : Int) := rfl
  simp only [h1, h2, Int.mul_one, Int.mul_neg]
  omega

/-- **Constructive Cutting Planes Refutation of `PHP_{n+1}^n` for ALL `n : Nat`:**
    a genuine kernel-checked `CPProofE` derivation object hitting `⟨[], 1⟩` (`0 ≥ 1`). -/
theorem php_cp_constructive_refutation (n : Nat) :
    CPProofE (phpCPIneqs n) ⟨[], 1⟩ := by
  have hp0_mem : pigeonIneq n 0 ∈ phpCPIneqs n := by
    unfold phpCPIneqs
    exact List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
  have hzero_scaled : CPProofE (phpCPIneqs n)
      ⟨scaleTerms (Int.ofNat 0) (pigeonIneq n 0).terms, Int.ofNat 0 * (pigeonIneq n 0).rhs⟩ :=
    CPProofE.scale 0 (pigeonIneq n 0) (CPProofE.ax _ hp0_mem)
  have hzero : CPProofE (phpCPIneqs n) ⟨[], 0⟩ := by
    have h1 := CPProofE.equiv _ [] (fun α => by rw [evalTerms_scale]; simp [evalTerms]) hzero_scaled
    simpa using h1
  have hsum := cpFoldAdd hzero (phpCPIneqs n) (fun _ h => h)
  rw [php_sumRHS_eq_one] at hsum
  exact CPProofE.equiv _ [] (php_sumTerms_eval_zero n) hsum

theorem php_cp_unsat_constructive (n : Nat) (α : Assignment) :
    ¬ (∀ I ∈ phpCPIneqs n, satIneq α I) :=
  cpE_contradiction_unsat (php_cp_constructive_refutation n) α

end Stage10CPConstructive
