/-!
# Core Lean 4 All-Words Pushforward Induction (Zero Mathlib)

Proves the universally quantified pushforward theorem over all finite operator words
in an arbitrary Left Ore Algebra with an associative action, using ONLY Lean 4 core
(no Mathlib, no Std, zero `sorry`, zero custom axioms).

Concrete instantiations of `LeftOreAlgebra` and `OreAction` for our algebras
(constant-twist multi-base dilation/shift/q-shift/D-finite algebras and non-constant-twist
Mahler algebras `K⟨D, S₁, …, S_k⟩`) are proved in the separate Mathlib-based development:
- `/workspace/research/ore-lean-general/NonConstOre.lean`:
  `NonConstOre.ncOreMul_ne_zero`, `NonConstOre.nc_left_ore`,
  `NonConstOre.NonConstDDModuleCtx.eval_ncOreMul`.
- `/workspace/research/ore-lean-general/ConstantTwistInstantiations.lean`:
  constant-twist embeddings via `NonConstOre.ofConstCtx`.
-/

namespace CorePushforward

universe u v

/-- An abstract operator algebra with zero, associative multiplication, no zero divisors,
    and the Left Ore property. -/
structure LeftOreAlgebra (Op : Type u) where
  zero : Op
  mul : Op → Op → Op
  mul_assoc : ∀ a b c : Op, mul (mul a b) c = mul a (mul b c)
  zero_mul : ∀ b : Op, mul zero b = zero
  mul_ne_zero : ∀ {a b : Op}, a ≠ zero → b ≠ zero → mul a b ≠ zero
  left_ore : ∀ {a b : Op}, a ≠ zero → b ≠ zero →
    ∃ q r : Op, q ≠ zero ∧ mul q a = mul r b

/-- An abstract module-like action of a `LeftOreAlgebra` on a type of functions/series. -/
structure OreAction {Op : Type u} (A : LeftOreAlgebra Op) (Elem : Type v) where
  eval : Op → Elem → Elem
  eval_mul : ∀ (P Q : Op) (f : Elem), eval (A.mul P Q) f = eval P (eval Q f)

/-- An elementary pushforward step `s` relating `f` to `g` via `A_s g = B_s f`,
    with both `A_s ≠ 0` and `B_s ≠ 0`. -/
structure Step {Op : Type u} (A : LeftOreAlgebra Op) where
  lhs : Op
  rhs : Op
  lhs_ne : lhs ≠ A.zero
  rhs_ne : rhs ≠ A.zero

/-- The semantic relation of an elementary step: `A_s g = B_s f`. -/
def StepRel {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    (act : OreAction A Elem) (s : Step A) (f g : Elem) : Prop :=
  act.eval s.lhs g = act.eval s.rhs f

/-- Semantic relation of a finite word of steps `w = [s₁, …, s_n]` chaining
    `f₀ ↦ f₁ ↦ ⋯ ↦ fₙ`. -/
inductive WordRel {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    (act : OreAction A Elem) : List (Step A) → Elem → Elem → Prop where
  | nil (f : Elem) : WordRel act [] f f
  | cons {s : Step A} {w : List (Step A)} {f g h : Elem} :
      StepRel act s f g → WordRel act w g h → WordRel act (s :: w) f h

/-- Words compose transitively under list append. -/
theorem WordRel.append {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    {act : OreAction A Elem} {w₁ w₂ : List (Step A)} {f g h : Elem}
    (h₁ : WordRel act w₁ f g) (h₂ : WordRel act w₂ g h) :
    WordRel act (w₁ ++ w₂) f h := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact WordRel.cons hs (ih h₂)

/-- In a Left Ore algebra with `0 · b = 0` and no zero divisors, the right witness `r`
    in `q · a = r · b` is automatically nonzero whenever `q ≠ 0` and `a ≠ 0`. -/
theorem left_ore_right_ne_zero {Op : Type u} (A : LeftOreAlgebra Op)
    {a b q r : Op} (ha : a ≠ A.zero) (hq : q ≠ A.zero)
    (heq : A.mul q a = A.mul r b) : r ≠ A.zero := by
  intro hr
  have hqa : A.mul q a ≠ A.zero := A.mul_ne_zero hq ha
  rw [hr, A.zero_mul] at heq
  exact hqa heq

/-- Single-step pushforward with explicit Ore elimination witnesses `(Q, L̃, L', R')`
    matching the certificate format verified by `check_certs.cprime`:
    `Q · L = L̃ · B`, `L' = L̃ · A`, `R' = Q(R)`, and `L' g = R'`. -/
theorem pushforward_step_witness
    {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    (act : OreAction A Elem)
    {s : Step A} {f g : Elem} {L : Op} {R : Elem}
    (hL : L ≠ A.zero)
    (heq : act.eval L f = R)
    (hstep : StepRel act s f g) :
    ∃ (Q Ltilde L' : Op) (R' : Elem),
      Q ≠ A.zero ∧ Ltilde ≠ A.zero ∧ L' ≠ A.zero ∧
      A.mul Q L = A.mul Ltilde s.rhs ∧
      L' = A.mul Ltilde s.lhs ∧
      R' = act.eval Q R ∧
      act.eval L' g = R' := by
  obtain ⟨Q, Ltilde, hQ, hore⟩ := A.left_ore hL s.rhs_ne
  have hLt : Ltilde ≠ A.zero := left_ore_right_ne_zero A hL hQ hore
  have hL' : A.mul Ltilde s.lhs ≠ A.zero := A.mul_ne_zero hLt s.lhs_ne
  refine ⟨Q, Ltilde, A.mul Ltilde s.lhs, act.eval Q R, hQ, hLt, hL', hore, rfl, rfl, ?_⟩
  calc
    act.eval (A.mul Ltilde s.lhs) g
        = act.eval Ltilde (act.eval s.lhs g) := act.eval_mul Ltilde s.lhs g
    _   = act.eval Ltilde (act.eval s.rhs f) := congrArg (act.eval Ltilde) hstep
    _   = act.eval (A.mul Ltilde s.rhs) f    := (act.eval_mul Ltilde s.rhs f).symm
    _   = act.eval (A.mul Q L) f             := congrArg (fun op => act.eval op f) hore.symm
    _   = act.eval Q (act.eval L f)          := act.eval_mul Q L f
    _   = act.eval Q R                       := congrArg (act.eval Q) heq

/-- Single-step pushforward (existential form). -/
theorem pushforward_step
    {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    (act : OreAction A Elem)
    {s : Step A} {f g : Elem} {L : Op} {R : Elem}
    (hL : L ≠ A.zero)
    (heq : act.eval L f = R)
    (hstep : StepRel act s f g) :
    ∃ (L' : Op) (R' : Elem), L' ≠ A.zero ∧ act.eval L' g = R' := by
  obtain ⟨_, _, L', R', _, _, hL', _, _, _, heq'⟩ :=
    pushforward_step_witness act hL heq hstep
  exact ⟨L', R', hL', heq'⟩

/-- **Master All-Words Pushforward Theorem**:
    Given any seed equation `L₀ f₀ = R₀` with `L₀ ≠ 0`, and any finite word `w` of
    elementary steps relating `f₀` to `fₙ`, there exist a nonzero operator `Lₙ ≠ 0`
    and a right-hand side `Rₙ` such that `Lₙ fₙ = Rₙ`.
    Notice that `Rₙ ≠ 0` is NOT required for validity: if `Rₙ = 0`, the resulting
    equation `Lₙ fₙ = 0` is still an exact nonzero-operator equation. -/
theorem pushforward_word
    {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    (act : OreAction A Elem)
    {w : List (Step A)} {f₀ fₙ : Elem} {L₀ : Op} {R₀ : Elem}
    (hL₀ : L₀ ≠ A.zero)
    (hseed : act.eval L₀ f₀ = R₀)
    (hword : WordRel act w f₀ fₙ) :
    ∃ (Lₙ : Op) (Rₙ : Elem), Lₙ ≠ A.zero ∧ act.eval Lₙ fₙ = Rₙ := by
  induction hword generalizing L₀ R₀ with
  | nil f =>
      exact ⟨L₀, R₀, hL₀, hseed⟩
  | cons hstep _ ih =>
      obtain ⟨L₁, R₁, hL₁, heq₁⟩ := pushforward_step act hL₀ hseed hstep
      exact ih hL₁ heq₁

/-- **Homogeneity Preservation Corollary**:
    If `Elem` has a zero element preserved by all operators (`eval P 0 = 0`), then any
    homogeneous seed equation `L₀ f₀ = 0` (`L₀ ≠ 0`) pushes forward along every finite
    word `w` to a homogeneous equation `Lₙ fₙ = 0` with `Lₙ ≠ 0`. -/
theorem pushforward_word_hom
    {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    (act : OreAction A Elem)
    (zero_elem : Elem)
    (heval_zero : ∀ P : Op, act.eval P zero_elem = zero_elem)
    {w : List (Step A)} {f₀ fₙ : Elem} {L₀ : Op}
    (hL₀ : L₀ ≠ A.zero)
    (hseed : act.eval L₀ f₀ = zero_elem)
    (hword : WordRel act w f₀ fₙ) :
    ∃ (Lₙ : Op), Lₙ ≠ A.zero ∧ act.eval Lₙ fₙ = zero_elem := by
  induction hword generalizing L₀ with
  | nil f =>
      exact ⟨L₀, hL₀, hseed⟩
  | cons hstep _ ih =>
      obtain ⟨Q, _, L₁, R₁, _, _, hL₁, _, _, hR₁, heq₁⟩ :=
        pushforward_step_witness act hL₀ hseed hstep
      have hR₁_zero : R₁ = zero_elem := by
        rw [hR₁, heval_zero Q]
      rw [hR₁_zero] at heq₁
      exact ih hL₁ heq₁

/-- **Tracked All-Words Pushforward** (strengthens `pushforward_word`, whose `∃ Rₙ` is
    satisfiable by `Rₙ := eval Lₙ fₙ` and so carries no information on its own).
    If `L f = P(R₀)` with `L, P ≠ 0`, then along any finite word the endpoint satisfies
    `Lₙ fₙ = Qₙ(R₀)` with `Lₙ, Qₙ ≠ 0`: the right-hand side is always an explicit
    nonzero operator applied to the ORIGINAL seed right-hand side `R₀`. -/
theorem pushforward_word_tracked
    {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    (act : OreAction A Elem)
    {w : List (Step A)} {f fₙ R₀ : Elem} {L P : Op}
    (hL : L ≠ A.zero) (hP : P ≠ A.zero)
    (h : act.eval L f = act.eval P R₀)
    (hword : WordRel act w f fₙ) :
    ∃ (Lₙ Qₙ : Op), Lₙ ≠ A.zero ∧ Qₙ ≠ A.zero ∧ act.eval Lₙ fₙ = act.eval Qₙ R₀ := by
  induction hword generalizing L P with
  | nil _ => exact ⟨L, P, hL, hP, h⟩
  | cons hstep _ ih =>
      obtain ⟨Q, _, L', R', hQ, _, hL', _, _, hR', heq'⟩ :=
        pushforward_step_witness act hL h hstep
      exact ih hL' (A.mul_ne_zero hQ hP)
        (by rw [heq', hR', act.eval_mul])

/-- Seed form of the tracked theorem for any nonempty word `s :: w`:
    from `L₀ f₀ = R₀` (`L₀ ≠ 0`) we get `Lₙ fₙ = Qₙ(R₀)` with `Lₙ, Qₙ ≠ 0`. -/
theorem pushforward_word_seed
    {Op : Type u} {Elem : Type v} {A : LeftOreAlgebra Op}
    (act : OreAction A Elem)
    {s : Step A} {w : List (Step A)} {f₀ f₁ fₙ R₀ : Elem} {L₀ : Op}
    (hL₀ : L₀ ≠ A.zero)
    (hseed : act.eval L₀ f₀ = R₀)
    (hstep : StepRel act s f₀ f₁)
    (hword : WordRel act w f₁ fₙ) :
    ∃ (Lₙ Qₙ : Op), Lₙ ≠ A.zero ∧ Qₙ ≠ A.zero ∧ act.eval Lₙ fₙ = act.eval Qₙ R₀ := by
  obtain ⟨Q, _, L', R', hQ, _, hL', _, _, hR', heq'⟩ :=
    pushforward_step_witness act hL₀ hseed hstep
  exact pushforward_word_tracked act hL' hQ (heq'.trans hR') hword

end CorePushforward
