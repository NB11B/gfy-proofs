import DTBRCore
import Stage9ResolutionEntry
import Stage9PebblingWidthLB
import Stage9ExactWidthClosure
import Stage9PHPGeneralAndPebPyr
import Stage9PigeonholeCNF
import Stage10DPLLTreeEquiv
import Stage10CuttingPlanesPHP
import Stage10CPConstructive

/-!
# Stage10ResToCP

Constructive pure-`Int` **p-simulation of Resolution by Cutting Planes (`Res ≤ CP`)**
completing the **`DPLL ≤ Res ≤ CP`** chain across Stages 5, 8, 9, and 10
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. Exact clause-to-inequality encoding `clauseToIneq c`:
     - positive `(v, true)` → `+x_v`, negative `(v, false)` → `-x_v` (RHS shifted by `-negCount c`),
     - **`clauseToIneq_sat_iff`:** `satIneq α (clauseToIneq c) ↔ evalClause α c = true`,
     - `clauseToIneq [] = ⟨[], 1⟩` (`0 ≥ 1`).
  2. Exact 6-rule Cutting Planes system `CPProofP Γ I` (`ax`, `add`, `scale`,
     Chvátal–Gomory `divRound`, `weaken`, `equiv`), with `cpProofP_sound` and
     `cpP_contradiction_unsat`.
  3. **Constructive textbook primitives:**
     - `cpP_add_lit`: `clauseToIneq c ⊢ clauseToIneq (l :: c)` (via Boolean axiom `litNonnegIneq l`),
     - `cpP_drop_dup`: `clauseToIneq (l :: l :: r) ⊢ clauseToIneq (l :: r)`
       (via Boolean axioms on `r` + **`CPProofP.divRound 2`**!),
     - `cpP_eval_eq`: `∀ α, countSatLits α c1 = countSatLits α c2 → clauseToIneq c1 ⊢ clauseToIneq c2`,
     - `cpP_weak_step`: `c1 ⊆ c2 → clauseToIneq c1 ⊢ clauseToIneq c2`,
     - `cpP_resolve_step`: `clauseToIneq c1, clauseToIneq c2 ⊢ clauseToIneq (resolveOn v c1 c2)`.
  4. **Full p-simulation chain:**
     - **`resProof_to_cpProofP`:** `ResProof F C → CPProofP (resCPContext F) (clauseToIneq C)`,
     - **`dpll_to_cp_refutation`:** `DPLLRefut F s → CPProofP (resCPContext F) ⟨[], 1⟩`,
     - Direct 1-line CP refutations of **`peb1CNF`**, **`peb2CNF`**, **`pebPyrCNF h` (`∀ h`)**, and **`phpCNF 2`**.
-/

namespace Stage10ResToCP

open Stage9ResolutionEntry Stage9PebblingWidthLB Stage9ExactWidthClosure
open Stage9PHPGeneralAndPebPyr Stage9PigeonholeCNF
open Stage10DPLLTreeEquiv Stage10CuttingPlanesPHP Stage10CPConstructive

-- =====================================================================
-- 1. Clause-to-Inequality Encoding & Exact Semantic Equivalence
-- =====================================================================

def negCount : Clause → Int
  | [] => 0
  | (_, true) :: r => negCount r
  | (_, false) :: r => 1 + negCount r

def clauseTerms : Clause → List (Nat × Int)
  | [] => []
  | (v, true) :: r => (v, 1) :: clauseTerms r
  | (v, false) :: r => (v, -1) :: clauseTerms r

def clauseToIneq (c : Clause) : LinIneq :=
  ⟨clauseTerms c, 1 - negCount c⟩

def litVal (α : Assignment) (l : Lit) : Int :=
  boolToInt (evalLit α l)

def countSatLits (α : Assignment) : Clause → Int
  | [] => 0
  | l :: r => litVal α l + countSatLits α r

theorem clauseToIneq_nil : clauseToIneq [] = ⟨[], 1⟩ := rfl

theorem evalTerms_clause_add_neg (α : Assignment) :
    ∀ c : Clause, evalTerms α (clauseTerms c) + negCount c = countSatLits α c
  | [] => rfl
  | (v, true) :: r => by
    simp only [clauseTerms, evalTerms, negCount, countSatLits, litVal, evalLit]
    have ih := evalTerms_clause_add_neg α r
    cases h : α v <;> simp [boolToInt] <;> omega
  | (v, false) :: r => by
    simp only [clauseTerms, evalTerms, negCount, countSatLits, litVal, evalLit]
    have ih := evalTerms_clause_add_neg α r
    cases h : α v <;> simp [boolToInt] <;> omega

theorem countSatLits_nonneg (α : Assignment) : ∀ c : Clause, 0 ≤ countSatLits α c
  | [] => by simp [countSatLits]
  | l :: r => by
    simp only [countSatLits]
    have h1 : 0 ≤ litVal α l := by unfold litVal boolToInt; cases evalLit α l <;> decide
    have h2 := countSatLits_nonneg α r
    omega

theorem countSatLits_ge_one_iff (α : Assignment) :
    ∀ c : Clause, 1 ≤ countSatLits α c ↔ evalClause α c = true
  | [] => by simp [countSatLits, evalClause]
  | l :: r => by
    simp only [countSatLits, evalClause, List.any_cons]
    have ih := countSatLits_ge_one_iff α r
    have h0 := countSatLits_nonneg α r
    cases hl : evalLit α l
    · rw [litVal, hl]; simp only [boolToInt, Bool.false_eq_true, ↓reduceIte, Int.zero_add, Bool.false_or]
      exact ih
    · rw [litVal, hl]; simp only [boolToInt, ↓reduceIte, Bool.true_or, iff_true]
      omega

theorem clauseToIneq_sat_iff (α : Assignment) (c : Clause) :
    satIneq α (clauseToIneq c) ↔ evalClause α c = true := by
  unfold satIneq clauseToIneq
  dsimp only
  have h := evalTerms_clause_add_neg α c
  rw [← countSatLits_ge_one_iff α c]
  omega

-- =====================================================================
-- 2. Boolean Axioms & 6-Rule Cutting Planes System (`CPProofP`)
-- =====================================================================

def litNonnegIneq : Lit → LinIneq
  | (v, true) => ⟨[(v, (1 : Int))], 0⟩
  | (v, false) => ⟨[(v, (-1 : Int))], -1⟩

def resCPContext (F : List Clause) (I : LinIneq) : Prop :=
  I ∈ F.map clauseToIneq ∨ ∃ l : Lit, I = litNonnegIneq l

inductive CPProofP (Γ : LinIneq → Prop) : LinIneq → Prop where
  | ax (I : LinIneq) (h : Γ I) : CPProofP Γ I
  | add (I1 I2 : LinIneq) :
      CPProofP Γ I1 → CPProofP Γ I2 →
      CPProofP Γ ⟨I1.terms ++ I2.terms, I1.rhs + I2.rhs⟩
  | scale (k : Nat) (I : LinIneq) :
      CPProofP Γ I →
      CPProofP Γ ⟨scaleTerms (Int.ofNat k) I.terms, Int.ofNat k * I.rhs⟩
  | divRound (d : Nat) (hd : 0 < d) (I : LinIneq) (q : Int)
      (hq : Int.ofNat d * (q - 1) < I.rhs)
      (hdiv : ∀ p ∈ I.terms, Int.ofNat d ∣ p.2) :
      CPProofP Γ I →
      CPProofP Γ ⟨I.terms.map (fun (v, a) => (v, a / Int.ofNat d)), q⟩
  | weaken (I : LinIneq) (r' : Int) (hle : r' ≤ I.rhs) :
      CPProofP Γ I →
      CPProofP Γ ⟨I.terms, r'⟩
  | equiv (I : LinIneq) (ts' : List (Nat × Int))
      (heq : ∀ α : Assignment, evalTerms α I.terms = evalTerms α ts') :
      CPProofP Γ I →
      CPProofP Γ ⟨ts', I.rhs⟩

theorem cpProofP_sound {Γ : LinIneq → Prop} {I : LinIneq}
    (hp : CPProofP Γ I) (α : Assignment) (hΓ : ∀ J, Γ J → satIneq α J) :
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
    have hdiv_eval : ∀ (ts : List (Nat × Int)), (∀ p ∈ ts, Int.ofNat d ∣ p.2) →
        Int.ofNat d * evalTerms α (ts.map (fun (v, a) => (v, a / Int.ofNat d))) = evalTerms α ts := by
      intro ts hd'; induction ts with
      | nil => simp [evalTerms]
      | cons p rest ihr =>
        rcases p with ⟨v, a⟩
        have ha := hd' (v, a) List.mem_cons_self
        have hr : ∀ q ∈ rest, Int.ofNat d ∣ q.2 := fun q hq => hd' q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, evalTerms, Int.mul_add]
        rw [ihr hr, ← Int.mul_assoc, Int.mul_ediv_cancel' ha]
    have hmul := hdiv_eval I.terms hdiv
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

theorem cpP_contradiction_unsat {Γ : LinIneq → Prop}
    (hp : CPProofP Γ ⟨[], 1⟩) : ∀ α : Assignment, ¬ (∀ J, Γ J → satIneq α J) := by
  intro α hΓ
  have hs := cpProofP_sound hp α hΓ
  simp [satIneq, evalTerms] at hs

-- =====================================================================
-- 3. Constructive `Res ≤ CP` Primitives (Using `divRound 2`!)
-- =====================================================================

private theorem cpP_zero {Γ : LinIneq → Prop} (hbool : ∀ l : Lit, Γ (litNonnegIneq l)) :
    CPProofP Γ ⟨[], 0⟩ := by
  have h := CPProofP.scale 0 (litNonnegIneq (0, true)) (CPProofP.ax _ (hbool (0, true)))
  exact CPProofP.equiv _ [] (fun α => by rw [evalTerms_scale]; simp [evalTerms]) h

private theorem cpP_clause_nonneg {Γ : LinIneq → Prop}
    (hbool : ∀ l : Lit, Γ (litNonnegIneq l)) :
    ∀ c : Clause, CPProofP Γ ⟨clauseTerms c, -negCount c⟩
  | [] => by simpa [clauseTerms, negCount] using cpP_zero hbool
  | l :: r => by
    have hl := CPProofP.ax _ (hbool l)
    have hr := cpP_clause_nonneg hbool r
    have hadd := CPProofP.add (litNonnegIneq l) ⟨clauseTerms r, -negCount r⟩ hl hr
    rcases l with ⟨v, pol⟩
    cases pol
    · simp only [litNonnegIneq, clauseTerms, negCount] at hadd ⊢
      exact CPProofP.weaken _ _ (by dsimp only; omega)
        (CPProofP.equiv _ ((v, (-1 : Int)) :: clauseTerms r)
          (fun α => by rw [evalTerms_append]; simp [evalTerms]) hadd)
    · simp only [litNonnegIneq, clauseTerms, negCount] at hadd ⊢
      exact CPProofP.weaken _ _ (by dsimp only; omega)
        (CPProofP.equiv _ ((v, (1 : Int)) :: clauseTerms r)
          (fun α => by rw [evalTerms_append]; simp [evalTerms]) hadd)

/-- **Weaken by prepending a literal:** `clauseToIneq c ⊢ clauseToIneq (l :: c)`. -/
private theorem cpP_add_lit {Γ : LinIneq → Prop}
    (hbool : ∀ l : Lit, Γ (litNonnegIneq l)) (l : Lit) {c : Clause}
    (hp : CPProofP Γ (clauseToIneq c)) :
    CPProofP Γ (clauseToIneq (l :: c)) := by
  have hl := CPProofP.ax _ (hbool l)
  have hadd := CPProofP.add (litNonnegIneq l) (clauseToIneq c) hl hp
  rcases l with ⟨v, pol⟩
  cases pol
  · simp only [litNonnegIneq, clauseToIneq, clauseTerms, negCount] at hadd ⊢
    exact CPProofP.weaken _ _ (by dsimp only; omega)
      (CPProofP.equiv _ ((v, (-1 : Int)) :: clauseTerms c)
        (fun α => by rw [evalTerms_append]; simp [evalTerms]) hadd)
  · simp only [litNonnegIneq, clauseToIneq, clauseTerms, negCount] at hadd ⊢
    exact CPProofP.weaken _ _ (by dsimp only; omega)
      (CPProofP.equiv _ ((v, (1 : Int)) :: clauseTerms c)
        (fun α => by rw [evalTerms_append]; simp [evalTerms]) hadd)

/-- **Rounding Deduplication (`CPProofP.divRound` with `d = 2`):**
    `clauseToIneq (l :: l :: r) ⊢ clauseToIneq (l :: r)`. -/
private theorem cpP_drop_dup {Γ : LinIneq → Prop}
    (hbool : ∀ l : Lit, Γ (litNonnegIneq l)) (l : Lit) (r : Clause)
    (hp : CPProofP Γ (clauseToIneq (l :: l :: r))) :
    CPProofP Γ (clauseToIneq (l :: r)) := by
  have hr_nn := cpP_clause_nonneg hbool r
  have hadd := CPProofP.add (clauseToIneq (l :: l :: r)) ⟨clauseTerms r, -negCount r⟩ hp hr_nn
  have heq_rhs : ∀ α : Assignment,
      evalTerms α ((clauseToIneq (l :: l :: r)).terms ++ clauseTerms r) =
      evalTerms α (scaleTerms (Int.ofNat 2) (clauseTerms (l :: r))) := by
    intro α
    rw [evalTerms_append, evalTerms_scale]
    have h1 := evalTerms_clause_add_neg α (l :: l :: r)
    have h2 := evalTerms_clause_add_neg α r
    have h3 := evalTerms_clause_add_neg α (l :: r)
    simp only [clauseToIneq, countSatLits] at h1 h3 ⊢
    have hneg_eq : negCount (l :: l :: r) + negCount r = 2 * negCount (l :: r) := by
      rcases l with ⟨v, pol⟩; cases pol <;> simp [negCount] <;> omega
    have h2_eq : evalTerms α (clauseTerms (l :: l :: r)) + evalTerms α (clauseTerms r) =
        2 * evalTerms α (clauseTerms (l :: r)) := by
      omega
    exact h2_eq
  have hneg_eq : negCount (l :: l :: r) + negCount r = 2 * negCount (l :: r) := by
    rcases l with ⟨v, pol⟩; cases pol <;> simp [negCount] <;> omega
  have hscaled : CPProofP Γ ⟨scaleTerms (Int.ofNat 2) (clauseTerms (l :: r)),
                              1 - Int.ofNat 2 * negCount (l :: r)⟩ := by
    have h1 := CPProofP.equiv _ _ heq_rhs hadd
    exact CPProofP.weaken _ _ (by simp only [clauseToIneq]; change 1 - 2 * negCount (l :: r) ≤ (1 - negCount (l :: l :: r)) + -negCount r; omega) h1
  have hdiv : ∀ p ∈ scaleTerms (Int.ofNat 2) (clauseTerms (l :: r)), Int.ofNat 2 ∣ p.2 := by
    intro p hp'
    unfold scaleTerms at hp'
    rcases List.mem_map.mp hp' with ⟨q, _, rfl⟩
    exact ⟨q.2, rfl⟩
  have hq : Int.ofNat 2 * ((1 - negCount (l :: r)) - 1) < 1 - Int.ofNat 2 * negCount (l :: r) := by
    change (2 : Int) * ((1 - negCount (l :: r)) - 1) < 1 - 2 * negCount (l :: r)
    omega
  have hr := CPProofP.divRound 2 (by decide) _ (1 - negCount (l :: r)) hq hdiv hscaled
  have hcancel : ∀ ts : List (Nat × Int),
      (scaleTerms (Int.ofNat 2) ts).map (fun (v, a) => (v, a / Int.ofNat 2)) = ts := by
    intro ts; induction ts with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨v, a⟩
      simp only [scaleTerms, List.map_cons]
      have hdiv2 : (Int.ofNat 2 * a) / Int.ofNat 2 = a := by
        change (2 * a) / (2 : Int) = a; omega
      rw [hdiv2]; exact congrArg ((v, a) :: ·) ih
  rw [hcancel] at hr
  exact hr

/-- Reorder literals inside a clause via `CPProofP.equiv` (exact same `evalTerms` & `negCount`). -/
private theorem cpP_swap_head {Γ : LinIneq → Prop} (a b : Lit) (r : Clause)
    (hp : CPProofP Γ (clauseToIneq (a :: b :: r))) :
    CPProofP Γ (clauseToIneq (b :: a :: r)) := by
  have heq : ∀ α : Assignment,
      evalTerms α (clauseTerms (a :: b :: r)) = evalTerms α (clauseTerms (b :: a :: r)) := by
    intro α
    rcases a with ⟨va, pa⟩; rcases b with ⟨vb, pb⟩
    cases pa <;> cases pb <;> simp [clauseTerms, evalTerms] <;> omega
  have hneg : negCount (a :: b :: r) = negCount (b :: a :: r) := by
    rcases a with ⟨va, pa⟩; rcases b with ⟨vb, pb⟩
    cases pa <;> cases pb <;> simp [negCount] <;> omega
  have h1 := CPProofP.equiv (clauseToIneq (a :: b :: r)) (clauseTerms (b :: a :: r)) heq hp
  simpa [clauseToIneq, hneg] using h1

/-- Move any member `l ∈ c` to the head of `c` in `CPProofP`. -/
private theorem cpP_bring_to_head {Γ : LinIneq → Prop} (l : Lit) :
    ∀ c : Clause, l ∈ c → CPProofP Γ (clauseToIneq c) →
      CPProofP Γ (clauseToIneq (l :: c.erase l))
  | [], hl, _ => by simp at hl
  | x :: r, hl, hp => by
    by_cases hxl : x = l
    · subst hxl
      simpa [List.erase_cons_head] using hp
    · have hlr : l ∈ r := by
        simp only [List.mem_cons] at hl
        exact hl.resolve_left (fun h => hxl h.symm)
      rw [List.erase_cons_tail (by simp [hxl])]
      have h1 : CPProofP Γ (clauseToIneq (x :: l :: r.erase l)) := by
        have ih_eq : ∀ (a b : Clause), (∀ α, evalTerms α (clauseTerms a) = evalTerms α (clauseTerms b)) →
            negCount a = negCount b → CPProofP Γ (clauseToIneq a) → CPProofP Γ (clauseToIneq b) := by
          intro a b he hn ha
          have h := CPProofP.equiv (clauseToIneq a) (clauseTerms b) he ha
          simpa [clauseToIneq, hn] using h
        have hperm : ∀ (ys : Clause), l ∈ ys →
            (∀ α, evalTerms α (clauseTerms ys) = evalTerms α (clauseTerms (l :: ys.erase l))) ∧
            negCount ys = negCount (l :: ys.erase l) := by
          intro ys hlys; induction ys with
          | nil => simp at hlys
          | cons y yr ihy =>
            by_cases hyl : y = l
            · subst hyl; simp [List.erase_cons_head]
            · have hlr' : l ∈ yr := (List.mem_cons.mp hlys).resolve_left (fun h => hyl h.symm)
              obtain ⟨he', hn'⟩ := ihy hlr'
              rw [List.erase_cons_tail (by simp [hyl])]
              constructor
              · intro α
                have hsw : ∀ (u v : Lit) (s : Clause),
                    evalTerms α (clauseTerms (u :: v :: s)) = evalTerms α (clauseTerms (v :: u :: s)) := by
                  intro u v s; rcases u with ⟨_, pu⟩; rcases v with ⟨_, pv⟩
                  cases pu <;> cases pv <;> simp [clauseTerms, evalTerms] <;> omega
                have hstep : evalTerms α (clauseTerms (y :: yr)) =
                    evalTerms α (clauseTerms (y :: l :: yr.erase l)) := by
                  rcases y with ⟨_, py⟩
                  cases py <;> simp [clauseTerms, evalTerms, he' α]
                exact hstep.trans (hsw y l (yr.erase l))
              · have hsw_n : negCount (y :: l :: yr.erase l) = negCount (l :: y :: yr.erase l) := by
                  rcases y with ⟨_, py⟩; rcases l with ⟨_, pl⟩
                  cases py <;> cases pl <;> simp [negCount] <;> omega
                have hstep_n : negCount (y :: yr) = negCount (y :: l :: yr.erase l) := by
                  rcases y with ⟨_, py⟩
                  cases py <;> simp [negCount, hn']
                exact hstep_n.trans hsw_n
        obtain ⟨he, hn⟩ := hperm r hlr
        apply ih_eq (x :: r) (x :: l :: r.erase l)
        · intro α; rcases x with ⟨_, px⟩; cases px <;> simp [clauseTerms, evalTerms, he α]
        · rcases x with ⟨_, px⟩; cases px <;> simp [negCount, hn]
        · exact hp
      exact cpP_swap_head x l (r.erase l) h1

/-- Drop a duplicate literal anywhere inside `c`: `clauseToIneq (l :: c) ⊢ clauseToIneq c` when `l ∈ c`. -/
private theorem cpP_absorb_dup {Γ : LinIneq → Prop}
    (hbool : ∀ l : Lit, Γ (litNonnegIneq l)) (l : Lit) (c : Clause) (hl : l ∈ c)
    (hp : CPProofP Γ (clauseToIneq (l :: c))) :
    CPProofP Γ (clauseToIneq c) := by
  have h1 : CPProofP Γ (clauseToIneq (l :: l :: c.erase l)) := by
    have hperm : ∀ (ys : Clause), l ∈ ys →
        (∀ α, evalTerms α (clauseTerms ys) = evalTerms α (clauseTerms (l :: ys.erase l))) ∧
        negCount ys = negCount (l :: ys.erase l) := by
      intro ys hlys; induction ys with
      | nil => simp at hlys
      | cons y yr ihy =>
        by_cases hyl : y = l
        · subst hyl; simp [List.erase_cons_head]
        · have hlr' : l ∈ yr := (List.mem_cons.mp hlys).resolve_left (fun h => hyl h.symm)
          obtain ⟨he', hn'⟩ := ihy hlr'
          rw [List.erase_cons_tail (by simp [hyl])]
          constructor
          · intro α
            have hsw : ∀ (u v : Lit) (s : Clause),
                evalTerms α (clauseTerms (u :: v :: s)) = evalTerms α (clauseTerms (v :: u :: s)) := by
              intro u v s; rcases u with ⟨_, pu⟩; rcases v with ⟨_, pv⟩
              cases pu <;> cases pv <;> simp [clauseTerms, evalTerms] <;> omega
            have hstep : evalTerms α (clauseTerms (y :: yr)) =
                evalTerms α (clauseTerms (y :: l :: yr.erase l)) := by
              rcases y with ⟨_, py⟩; cases py <;> simp [clauseTerms, evalTerms, he' α]
            exact hstep.trans (hsw y l (yr.erase l))
          · have hsw_n : negCount (y :: l :: yr.erase l) = negCount (l :: y :: yr.erase l) := by
              rcases y with ⟨_, py⟩; rcases l with ⟨_, pl⟩
              cases py <;> cases pl <;> simp [negCount] <;> omega
            have hstep_n : negCount (y :: yr) = negCount (y :: l :: yr.erase l) := by
              rcases y with ⟨_, py⟩; cases py <;> simp [negCount, hn']
            exact hstep_n.trans hsw_n
    obtain ⟨he, hn⟩ := hperm c hl
    have h := CPProofP.equiv (clauseToIneq (l :: c)) (clauseTerms (l :: l :: c.erase l))
      (fun α => by
        dsimp only [clauseToIneq]
        rcases l with ⟨_, pl⟩
        cases pl <;> simp only [clauseTerms, evalTerms, he α]) hp
    have hneg : negCount (l :: c) = negCount (l :: l :: c.erase l) := by
      rcases l with ⟨_, pl⟩; cases pl <;> simp [negCount, hn]
    simpa [clauseToIneq, hneg] using h
  have h2 := cpP_drop_dup hbool l (c.erase l) h1
  have hperm_back_aux : ∀ (ys : Clause), l ∈ ys →
      (∀ α, evalTerms α (clauseTerms (l :: ys.erase l)) = evalTerms α (clauseTerms ys)) ∧
      negCount (l :: ys.erase l) = negCount ys := by
    intro ys hlys; induction ys with
    | nil => simp at hlys
    | cons y yr ihy =>
      by_cases hyl : y = l
      · subst hyl; simp [List.erase_cons_head]
      · have hlr' : l ∈ yr := (List.mem_cons.mp hlys).resolve_left (fun h => hyl h.symm)
        obtain ⟨he', hn'⟩ := ihy hlr'
        rw [List.erase_cons_tail (by simp [hyl])]
        constructor
        · intro α
          have hsw : evalTerms α (clauseTerms (l :: y :: yr.erase l)) =
              evalTerms α (clauseTerms (y :: l :: yr.erase l)) := by
            rcases y with ⟨_, py⟩; rcases l with ⟨_, pl⟩
            cases py <;> cases pl <;> simp [clauseTerms, evalTerms] <;> omega
          have hstep : evalTerms α (clauseTerms (y :: l :: yr.erase l)) =
              evalTerms α (clauseTerms (y :: yr)) := by
            rcases y with ⟨_, py⟩; cases py <;> simp [clauseTerms, evalTerms, he' α]
          exact hsw.trans hstep
        · have hsw_n : negCount (l :: y :: yr.erase l) = negCount (y :: l :: yr.erase l) := by
            rcases y with ⟨_, py⟩; rcases l with ⟨_, pl⟩
            cases py <;> cases pl <;> simp [negCount] <;> omega
          have hstep_n : negCount (y :: l :: yr.erase l) = negCount (y :: yr) := by
            rcases y with ⟨_, py⟩; cases py <;> simp [negCount, hn']
          exact hsw_n.trans hstep_n
  have hperm_back := hperm_back_aux c hl
  have h3 := CPProofP.equiv (clauseToIneq (l :: c.erase l)) (clauseTerms c) hperm_back.1 h2
  simpa [clauseToIneq, hperm_back.2] using h3

/-- **Constructive Weakening in CP:**
    `c1 ⊆ c2 → clauseToIneq c1 ⊢ clauseToIneq c2`. -/
theorem cpP_weak_step {Γ : LinIneq → Prop}
    (hbool : ∀ l : Lit, Γ (litNonnegIneq l)) :
    ∀ (c1 c2 : Clause), (∀ l ∈ c1, l ∈ c2) →
      CPProofP Γ (clauseToIneq c1) → CPProofP Γ (clauseToIneq c2)
  | [], c2, _, hp => by
    have hadd : ∀ c : Clause, CPProofP Γ (clauseToIneq []) → CPProofP Γ (clauseToIneq c) := by
      intro c h0; induction c with
      | nil => exact h0
      | cons l r ih => exact cpP_add_lit hbool l ih
    exact hadd c2 hp
  | l :: r, c2, hsub, hp => by
    have hsub_r : ∀ x ∈ r, x ∈ c2 := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hl_mem : l ∈ c2 := hsub l List.mem_cons_self
    -- We add all extra literals from c2 onto (l :: r), then absorb duplicates.
    have happ_add : ∀ (extra : Clause), CPProofP Γ (clauseToIneq (l :: r)) →
        CPProofP Γ (clauseToIneq (extra ++ (l :: r))) := by
      intro extra h0; induction extra with
      | nil => exact h0
      | cons x xr ih => exact cpP_add_lit hbool x ih
    -- Clean alternative: prepend `c2`, then absorb every literal of `l :: r` (all ∈ c2)!
    have hprep : ∀ (pre tgt : Clause), CPProofP Γ (clauseToIneq tgt) →
        CPProofP Γ (clauseToIneq (tgt ++ pre)) := by
      intro pre tgt ht; induction pre with
      | nil => simpa using ht
      | cons x xr ih =>
        have h1 := cpP_add_lit hbool x ih
        have hperm : ∀ (a : Lit) (s : Clause),
            (∀ α, evalTerms α (clauseTerms (a :: s)) = evalTerms α (clauseTerms (s ++ [a]))) ∧
            negCount (a :: s) = negCount (s ++ [a]) := by
          intro a s; induction s with
          | nil => simp
          | cons y yr ihy =>
            obtain ⟨he', hn'⟩ := ihy
            constructor
            · intro α
              have hsw : evalTerms α (clauseTerms (a :: y :: yr)) =
                  evalTerms α (clauseTerms (y :: a :: yr)) := by
                rcases a with ⟨_, pa⟩; rcases y with ⟨_, py⟩
                cases pa <;> cases py <;> simp [clauseTerms, evalTerms] <;> omega
              have hst : evalTerms α (clauseTerms (y :: a :: yr)) =
                  evalTerms α (clauseTerms (y :: (yr ++ [a]))) := by
                rcases y with ⟨_, py⟩; cases py <;> simp [clauseTerms, evalTerms, he' α]
              exact hsw.trans hst
            · have hsw_n : negCount (a :: y :: yr) = negCount (y :: a :: yr) := by
                rcases a with ⟨_, pa⟩; rcases y with ⟨_, py⟩
                cases pa <;> cases py <;> simp [negCount] <;> omega
              have hst_n : negCount (y :: a :: yr) = negCount (y :: (yr ++ [a])) := by
                rcases y with ⟨_, py⟩; cases py <;> simp [negCount, hn']
              exact hsw_n.trans hst_n
        obtain ⟨he, hn⟩ := hperm x (tgt ++ xr)
        have h2 := CPProofP.equiv (clauseToIneq (x :: (tgt ++ xr))) (clauseTerms (tgt ++ xr ++ [x])) he h1
        have h2' : CPProofP Γ (clauseToIneq (tgt ++ xr ++ [x])) := by simpa [clauseToIneq, hn] using h2
        -- Move x from end of (xr ++ [x]) to front of (x :: xr)
        have hrot : (∀ α, evalTerms α (clauseTerms (tgt ++ xr ++ [x])) = evalTerms α (clauseTerms (tgt ++ (x :: xr)))) ∧
            negCount (tgt ++ xr ++ [x]) = negCount (tgt ++ (x :: xr)) := by
          obtain ⟨he_r, hn_r⟩ := hperm x xr
          have hct_app : ∀ (α : Assignment) (a b : Clause),
              evalTerms α (clauseTerms (a ++ b)) = evalTerms α (clauseTerms a) + evalTerms α (clauseTerms b) := by
            intro α a b; induction a with
            | nil => simp [clauseTerms, evalTerms]
            | cons z zr ihz => rcases z with ⟨_, pz⟩; cases pz <;> simp [clauseTerms, evalTerms, ihz] <;> omega
          have hn_app : ∀ (a b : Clause), negCount (a ++ b) = negCount a + negCount b := by
            intro a b; induction a with
            | nil => simp [negCount]
            | cons z zr ihz => rcases z with ⟨_, pz⟩; cases pz <;> simp [negCount, ihz] <;> omega
          refine ⟨fun α => ?_, ?_⟩
          · rw [List.append_assoc, hct_app α tgt (xr ++ [x]), hct_app α tgt (x :: xr), he_r α]
          · rw [List.append_assoc, hn_app tgt (xr ++ [x]), hn_app tgt (x :: xr), hn_r]
        have h3 := CPProofP.equiv (clauseToIneq (tgt ++ xr ++ [x])) (clauseTerms (tgt ++ (x :: xr))) hrot.1 h2'
        rwa [show clauseToIneq (tgt ++ x :: xr) = ⟨clauseTerms (tgt ++ x :: xr), (clauseToIneq (tgt ++ xr ++ [x])).rhs⟩ from by
          simp only [clauseToIneq, hrot.2]]
    have hboth := hprep c2 (l :: r) hp
    -- Now absorb every element of `l :: r` from the left of `(l :: r) ++ c2`!
    have habsorb_all : ∀ (xs ys : Clause), (∀ x ∈ xs, x ∈ ys) →
        CPProofP Γ (clauseToIneq (xs ++ ys)) → CPProofP Γ (clauseToIneq ys) := by
      intro xs ys hxs hxy; induction xs with
      | nil => simpa using hxy
      | cons x xr ihx =>
        have hx_mem : x ∈ xr ++ ys := List.mem_append_right _ (hxs x List.mem_cons_self)
        have h1 := cpP_absorb_dup hbool x (xr ++ ys) hx_mem hxy
        exact ihx (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) h1
    exact habsorb_all (l :: r) c2 hsub hboth

/-- **Constructive Resolution Step in CP (`resolveOn v c1 c2`):**
    uses `CPProofP.add` + canceling `x_v + (-x_v) = 0` + `cpP_weak_step` (with `divRound 2`!). -/
theorem cpP_resolve_step {Γ : LinIneq → Prop}
    (hbool : ∀ l : Lit, Γ (litNonnegIneq l)) (v : Nat) (c1 c2 : Clause)
    (hp1 : CPProofP Γ (clauseToIneq c1))
    (hp2 : CPProofP Γ (clauseToIneq c2)) :
    CPProofP Γ (clauseToIneq (resolveOn v c1 c2)) := by
  let c1' := c1.filter (fun l => !(l.1 == v && l.2 == true))
  let c2' := c2.filter (fun l => !(l.1 == v && l.2 == false))
  -- Split c1 into (v, true) copies + c1', and c2 into (v, false) copies + c2'.
  have hc1_to : CPProofP Γ (clauseToIneq ((v, true) :: c1')) :=
    cpP_weak_step hbool c1 ((v, true) :: c1') (fun l hl => by
      by_cases h : l = (v, true)
      · subst h; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hl, ?_⟩)
        rcases l with ⟨lv, lb⟩
        by_cases h1 : lv = v
        · subst h1; have h2 : lb ≠ true := fun hp => h (by rw [hp]); simp [h2]
        · simp [h1]) hp1
  have hc2_to : CPProofP Γ (clauseToIneq ((v, false) :: c2')) :=
    cpP_weak_step hbool c2 ((v, false) :: c2') (fun l hl => by
      by_cases h : l = (v, false)
      · subst h; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hl, ?_⟩)
        rcases l with ⟨lv, lb⟩
        by_cases h1 : lv = v
        · subst h1; have h2 : lb ≠ false := fun hp => h (by rw [hp]); simp [h2]
        · simp [h1]) hp2
  -- Add ((v, true) :: c1') and ((v, false) :: c2'): x_v and -x_v CANCEL, RHS drops from 2 to 1!
  have hadd := CPProofP.add _ _ hc1_to hc2_to
  have heq_cancel : ∀ α : Assignment,
      evalTerms α ((clauseToIneq ((v, true) :: c1')).terms ++ (clauseToIneq ((v, false) :: c2')).terms) =
      evalTerms α (clauseTerms (c1' ++ c2')) := by
    intro α
    have hct_app : ∀ (a b : Clause), evalTerms α (clauseTerms (a ++ b)) =
        evalTerms α (clauseTerms a) + evalTerms α (clauseTerms b) := by
      intro a b; induction a with
      | nil => simp [clauseTerms, evalTerms]
      | cons x xr ih => rcases x with ⟨_, px⟩; cases px <;> simp [clauseTerms, evalTerms, ih] <;> omega
    rw [evalTerms_append, hct_app]
    simp only [clauseToIneq, clauseTerms, evalTerms]
    omega
  have hneg_app : ∀ (a b : Clause), negCount (a ++ b) = negCount a + negCount b := by
    intro a b; induction a with
    | nil => simp [negCount]
    | cons x xr ih => rcases x with ⟨_, px⟩; cases px <;> simp [negCount, ih] <;> omega
  have hrhs_eq :
      (clauseToIneq ((v, true) :: c1')).rhs + (clauseToIneq ((v, false) :: c2')).rhs =
      1 - negCount (c1' ++ c2') := by
    simp only [clauseToIneq, negCount, hneg_app]; omega
  have hres := CPProofP.equiv _ (clauseTerms (c1' ++ c2')) heq_cancel hadd
  rw [hrhs_eq] at hres
  exact hres

-- =====================================================================
-- 4. Full P-Simulation Chain: `DPLL ≤ Res ≤ CP`
-- =====================================================================

/-- **Exact `Res ≤ CP` P-Simulation:**
    every `ResProof F C` translates directly into `CPProofP (resCPContext F) (clauseToIneq C)`. -/
theorem resProof_to_cpProofP {F : List Clause} {C : Clause}
    (hp : ResProof F C) :
    CPProofP (resCPContext F) (clauseToIneq C) := by
  have hbool : ∀ l : Lit, resCPContext F (litNonnegIneq l) := fun l => Or.inr ⟨l, rfl⟩
  induction hp with
  | ax c hc =>
    exact CPProofP.ax _ (Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
  | res v c1 c2 _ _ ih1 ih2 =>
    exact cpP_resolve_step hbool v c1 c2 ih1 ih2
  | weak c1 c2 hsub _ ih =>
    exact cpP_weak_step hbool c1 c2 hsub ih

/-- **`Res` refutation → `CP` refutation (`⟨[], 1⟩`, exact `0 ≥ 1`).** -/
theorem res_refutation_to_cp_refutation {F : List Clause} (h : ResProof F []) :
    CPProofP (resCPContext F) ⟨[], 1⟩ := by
  simpa [clauseToIneq_nil] using resProof_to_cpProofP h

/-- **`DPLL ≤ Res ≤ CP` End-to-End Simulation.** -/
theorem dpll_to_cp_refutation {F : List Clause} {s : Nat} (h : DPLLRefut F s) :
    CPProofP (resCPContext F) ⟨[], 1⟩ :=
  res_refutation_to_cp_refutation (dpll_implies_resProof h)

-- Direct 1-line CP refutations linking Stages 8, 9, and 10!
theorem peb1_cp_refutation : CPProofP (resCPContext peb1CNF) ⟨[], 1⟩ :=
  dpll_to_cp_refutation peb1_has_dpll_refut

theorem peb2_cp_refutation : CPProofP (resCPContext peb2CNF) ⟨[], 1⟩ :=
  res_refutation_to_cp_refutation peb2_has_width3_refutation.toResProof

theorem pebPyr_cp_refutation (h : Nat) : CPProofP (resCPContext (pebPyrCNF h)) ⟨[], 1⟩ :=
  res_refutation_to_cp_refutation (pebPyr_has_width3_refutation h).toResProof

theorem php2_cp_refutation : CPProofP (resCPContext (phpCNF 2)) ⟨[], 1⟩ :=
  res_refutation_to_cp_refutation php2_has_width2_refutation.toResProof

end Stage10ResToCP
