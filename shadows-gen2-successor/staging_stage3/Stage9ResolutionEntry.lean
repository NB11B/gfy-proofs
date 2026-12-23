import DTBRCore
import Stage5SharpSATDAGBounds
import Stage8DAGPebbling

/-!
# Stage9ResolutionEntry

Stage 9 entry point: **pure-`Nat` propositional Resolution & pebbling-to-width bridge**
built directly on `Stage5SharpSATDAGBounds` and `Stage8DAGPebbling`
(zero Mathlib, zero floats, zero rationals, zero `sorry`):

  1. Propositional syntax & semantics: `Lit := Nat × Bool`, `Clause := List Lit`,
     `clauseWidth c := c.length`, `evalLit`, `evalClause`, `evalCNF`.
  2. Resolution rule `resolveOn v c1 c2`:
     - **`resolve_sound`:** preserves satisfaction under every assignment `α : Nat → Bool`.
     - **`resolve_width_le`:** `clauseWidth (resolveOn v c1 c2) ≤ clauseWidth c1 + clauseWidth c2`.
  3. Inductive derivation `ResProof F C` (axiom, resolution, weakening):
     - **`resProof_sound`:** every derivable clause is entailed by `F`.
     - **`res_refutation_unsat`:** `ResProof F []` implies `F` is unsatisfiable.
  4. **Pebbling-to-Resolution Bridge:**
     - `pebAxiom preds v`: clause `(preds v).map (·, false) ++ [(v, true)]`
     - `pebAxiom_width`: `clauseWidth (pebAxiom preds v) = (preds v).length + 1`
     - `peb_width_keyVol_lb`: connects resolution axiom width to `Stage5SharpSATDAGBounds.keyVol`
     - Concrete verified **refutation of `Peb_1`** (`{x_0, ¬x_0 ∨ x_1, ¬x_1} ⊢ □`).
-/

namespace Stage9ResolutionEntry

open Stage5SharpSATDAGBounds Stage8DAGPebbling

-- =====================================================================
-- 1. Propositional Clauses, Width & Semantics
-- =====================================================================

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Assignment := Nat → Bool

def clauseWidth (c : Clause) : Nat := c.length

def evalLit (α : Assignment) (l : Lit) : Bool := α l.1 == l.2

def evalClause (α : Assignment) (c : Clause) : Bool :=
  c.any (evalLit α)

def evalCNF (α : Assignment) (F : List Clause) : Bool :=
  F.all (evalClause α)

def resolveOn (v : Nat) (c1 c2 : Clause) : Clause :=
  c1.filter (fun l => !(l.1 == v && l.2 == true)) ++
  c2.filter (fun l => !(l.1 == v && l.2 == false))

theorem evalClause_append (α : Assignment) (c1 c2 : Clause) :
    evalClause α (c1 ++ c2) = (evalClause α c1 || evalClause α c2) := by
  unfold evalClause
  exact List.any_append

/-- **Soundness of Resolution:** if `α` satisfies both `c1` and `c2`,
    then `α` satisfies their resolvent `resolveOn v c1 c2`. -/
theorem resolve_sound (α : Assignment) (v : Nat) (c1 c2 : Clause)
    (h1 : evalClause α c1 = true) (h2 : evalClause α c2 = true) :
    evalClause α (resolveOn v c1 c2) = true := by
  unfold resolveOn
  rw [evalClause_append]
  unfold evalClause at h1 h2
  rw [List.any_eq_true] at h1 h2
  obtain ⟨l1, hl1_mem, hl1_ev⟩ := h1
  obtain ⟨l2, hl2_mem, hl2_ev⟩ := h2
  cases hv : α v
  · -- α v = false, so l1 cannot be (v, true)
    have hkept : !(l1.1 == v && l1.2 == true) = true := by
      unfold evalLit at hl1_ev
      by_cases he : l1.1 = v
      · subst he
        rw [hv] at hl1_ev
        have hp : l1.2 = false := by cases h : l1.2 <;> simp_all
        simp [hp]
      · simp [he]
    have hmem : l1 ∈ c1.filter (fun l => !(l.1 == v && l.2 == true)) :=
      List.mem_filter.mpr ⟨hl1_mem, hkept⟩
    have hany : evalClause α (c1.filter (fun l => !(l.1 == v && l.2 == true))) = true :=
      List.any_eq_true.mpr ⟨l1, hmem, hl1_ev⟩
    rw [hany]; rfl
  · -- α v = true, so l2 cannot be (v, false)
    have hkept : !(l2.1 == v && l2.2 == false) = true := by
      unfold evalLit at hl2_ev
      by_cases he : l2.1 = v
      · subst he
        rw [hv] at hl2_ev
        have hp : l2.2 = true := by cases h : l2.2 <;> simp_all
        simp [hp]
      · simp [he]
    have hmem : l2 ∈ c2.filter (fun l => !(l.1 == v && l.2 == false)) :=
      List.mem_filter.mpr ⟨hl2_mem, hkept⟩
    have hany : evalClause α (c2.filter (fun l => !(l.1 == v && l.2 == false))) = true :=
      List.any_eq_true.mpr ⟨l2, hmem, hl2_ev⟩
    rw [hany]; simp

/-- Width bound for a single resolution step. -/
theorem resolve_width_le (v : Nat) (c1 c2 : Clause) :
    clauseWidth (resolveOn v c1 c2) ≤ clauseWidth c1 + clauseWidth c2 := by
  unfold clauseWidth resolveOn
  rw [List.length_append]
  have h1 := List.length_filter_le (fun l : Lit => !(l.1 == v && l.2 == true)) c1
  have h2 := List.length_filter_le (fun l : Lit => !(l.1 == v && l.2 == false)) c2
  omega

-- =====================================================================
-- 2. Resolution Proofs & Refutation Soundness
-- =====================================================================

inductive ResProof (F : List Clause) : Clause → Prop where
  | ax (c : Clause) (h : c ∈ F) : ResProof F c
  | res (v : Nat) (c1 c2 : Clause) :
      ResProof F c1 → ResProof F c2 → ResProof F (resolveOn v c1 c2)
  | weak (c1 c2 : Clause) :
      (∀ l ∈ c1, l ∈ c2) → ResProof F c1 → ResProof F c2

theorem resProof_sound {F : List Clause} {C : Clause}
    (hp : ResProof F C) (α : Assignment) (hF : evalCNF α F = true) :
    evalClause α C = true := by
  induction hp with
  | ax c hc =>
    unfold evalCNF at hF
    exact (List.all_eq_true.mp hF) c hc
  | res v c1 c2 _ _ ih1 ih2 =>
    exact resolve_sound α v c1 c2 ih1 ih2
  | weak c1 c2 hsub _ ih =>
    unfold evalClause at ih ⊢
    rw [List.any_eq_true] at ih ⊢
    obtain ⟨l, hl, hev⟩ := ih
    exact ⟨l, hsub l hl, hev⟩

theorem evalClause_nil (α : Assignment) : evalClause α [] = false := rfl

/-- **Refutation Soundness:** any formula `F` with a Resolution refutation
    (`ResProof F []`) is unsatisfiable. -/
theorem res_refutation_unsat {F : List Clause} (h : ResProof F []) :
    ∀ α : Assignment, evalCNF α F = false := by
  intro α
  cases hF : evalCNF α F with
  | false => rfl
  | true =>
    have hc := resProof_sound h α hF
    rw [evalClause_nil] at hc
    exact absurd hc (by decide)

-- =====================================================================
-- 3. Pebbling-to-Resolution Bridge (`Stage8DAGPebbling` + `keyVol`)
-- =====================================================================

/-- Pebbling implication clause: `(⋀_{u ∈ preds v} u) → v`. -/
def pebAxiom (preds : Nat → List Nat) (v : Nat) : Clause :=
  (preds v).map (fun u => (u, false)) ++ [(v, true)]

theorem pebAxiom_width (preds : Nat → List Nat) (v : Nat) :
    clauseWidth (pebAxiom preds v) = (preds v).length + 1 := by
  unfold clauseWidth pebAxiom
  simp [List.length_append, List.length_map]

/-- Bridges resolution axiom width directly to `Stage8DAGPebbling.step_space_ge_fanin`
    and `Stage5SharpSATDAGBounds.keyVol`. -/
theorem peb_width_keyVol_lb (preds : Nat → List Nat) (cur next : List Nat) (v : Nat)
    (hstep : validStep preds cur next)
    (hv_next : v ∈ next) (hv_not : v ∉ cur)
    (hnd : (preds v).Nodup) :
    clauseWidth (pebAxiom preds v) ≤ cur.length + 1 ∧
    keyVol (clauseWidth (pebAxiom preds v)) ≤ keyVol (cur.length + 1) := by
  have hge := step_space_ge_fanin preds cur next v hstep hv_next hv_not hnd
  rw [pebAxiom_width]
  refine ⟨by omega, ?_⟩
  unfold keyVol
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Concrete minimal pebbling contradiction `Peb_1`:
    `[x_0]` (source), `[¬x_0, x_1]` (implication), `[¬x_1]` (negated target). -/
def peb1CNF : List Clause :=
  [ [(0, true)]
  , [(0, false), (1, true)]
  , [(1, false)]
  ]

theorem peb1_has_refutation : ResProof peb1CNF [] := by
  have h0 : ResProof peb1CNF [(0, true)] := ResProof.ax _ (by simp [peb1CNF])
  have h01 : ResProof peb1CNF [(0, false), (1, true)] := ResProof.ax _ (by simp [peb1CNF])
  have h1n : ResProof peb1CNF [(1, false)] := ResProof.ax _ (by simp [peb1CNF])
  have h1 : ResProof peb1CNF [(1, true)] := by
    have hr := ResProof.res 0 [(0, true)] [(0, false), (1, true)] h0 h01
    simpa [resolveOn] using hr
  have hempty : ResProof peb1CNF [] := by
    have hr := ResProof.res 1 [(1, true)] [(1, false)] h1 h1n
    simpa [resolveOn] using hr
  exact hempty

theorem peb1_unsat : ∀ α : Assignment, evalCNF α peb1CNF = false :=
  res_refutation_unsat peb1_has_refutation

/-- **BSW-style Pure-`Nat` Width-to-Size Envelope:**
    If width `w` satisfies `w ≥ k` and `size ≥ keyVol (w - 1) = 2^(w - 1)`,
    then `size ≥ 2^(k - 1)` — swept across **`k ∈ {2, 4, 8, 16}`**. -/
theorem width_lb_implies_size_lb (k w size : Nat)
    (hw : k ≤ w) (hs : keyVol (w - 1) ≤ size) :
    keyVol (k - 1) ≤ size := by
  have hmono : keyVol (k - 1) ≤ keyVol (w - 1) := by
    unfold keyVol
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem width_size_sweep_2_4_8_16 :
    keyVol (2 - 1) = 2 ∧
    keyVol (4 - 1) = 8 ∧
    keyVol (8 - 1) = 128 ∧
    keyVol (16 - 1) = 32768 := by
  decide

end Stage9ResolutionEntry
