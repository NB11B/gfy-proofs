/-!
# DTBRCore — Single Root Kernel for the DTBR Unified Spine (Lean 4.37.1, Zero Mathlib)

Every adapter module in `dtbr_core_spine/` literally `import`s this file and instantiates
its shared algebraic structures—zero duplicated proofs, zero Mathlib, zero `sorry`, zero warnings.
-/

namespace DTBRCore

/-- 4-lane exact integer carrier. -/
structure DTBR4 where
  w0 : Int
  w1 : Int
  w2 : Int
  w3 : Int
deriving DecidableEq

/-- Composition, iteration, and conjugation primitives over any state type. -/
def Comp {α : Type} (g f : α → α) : α → α := fun x => g (f x)

def Iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => Iter f k (f x)

def Conj {α : Type} (g gInv f : α → α) : α → α := fun x => gInv (f (g x))

def foldOps {α : Type} (ops : List (α → α)) (x : α) : α :=
  ops.foldl (fun acc f => f acc) x

/-! ## Shared Law 1: `MonoidInvariant` -/

structure MonoidInvariant where
  α : Type
  mul : α → α → α
  one : α
  norm : α → Int
  norm_one : norm one = 1
  norm_mul : ∀ x y : α, norm (mul x y) = norm x * norm y

theorem MonoidInvariant.unit_preserves_norm (M : MonoidInvariant) (u x : M.α)
    (hu : M.norm u = 1) : M.norm (M.mul u x) = M.norm x := by
  rw [M.norm_mul, hu, Int.one_mul]

theorem MonoidInvariant.iter_unit_preserves_norm (M : MonoidInvariant) (u x : M.α)
    (hu : M.norm u = 1) : ∀ k : Nat, M.norm (Iter (fun s => M.mul u s) k x) = M.norm x := by
  intro k
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Iter]
    rw [ih (M.mul u x), M.unit_preserves_norm u x hu]

/-! ## Shared Law 2: `SmoothExclusion` -/

def IsEuclidPrime (q : Nat) : Prop :=
  1 < q ∧ ∀ a b : Nat, q ∣ a * b → q ∣ a ∨ q ∣ b

def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (b, e) :: rest => b ^ e * prodPow rest

theorem prime_not_dvd_one {q : Nat} (hq : 1 < q) : ¬ (q ∣ 1) := by
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

theorem prime_not_dvd_mul {q a b : Nat} (hq : IsEuclidPrime q)
    (ha : ¬ (q ∣ a)) (hb : ¬ (q ∣ b)) : ¬ (q ∣ a * b) := by
  intro h
  cases hq.2 a b h with
  | inl hqa => exact ha hqa
  | inr hqb => exact hb hqb

theorem prime_not_dvd_pow {q b : Nat} (hq : IsEuclidPrime q)
    (hb : ¬ (q ∣ b)) : ∀ k : Nat, ¬ (q ∣ b ^ k) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.pow_zero]
    exact prime_not_dvd_one hq.1
  | succ k ih =>
    rw [Nat.pow_succ]
    exact prime_not_dvd_mul hq ih hb

theorem prime_not_dvd_smooth_prod {q : Nat} (hq : IsEuclidPrime q) :
    ∀ bs : List (Nat × Nat), (∀ p ∈ bs, ¬ (q ∣ p.1)) → ¬ (q ∣ prodPow bs) := by
  intro bs hmem
  induction bs with
  | nil =>
    simp only [prodPow]
    exact prime_not_dvd_one hq.1
  | cons hd rest ih =>
    simp only [prodPow]
    have hhd : ¬ (q ∣ hd.1) := hmem hd (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, ¬ (q ∣ p.1) := fun p hp => hmem p (List.mem_cons_of_mem hd hp)
    exact prime_not_dvd_mul hq (prime_not_dvd_pow hq hhd hd.2) (ih hrest)

theorem euclid_prime_of_fin_mod {q : Nat} (hq : 1 < q)
    (hfin : ∀ x y : Fin q, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % q ≠ 0) :
    IsEuclidPrime q := by
  refine ⟨hq, ?_⟩
  intro a b h
  have hpos : 0 < q := by omega
  have hm : (a * b) % q = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at hm
  by_cases ha0 : a % q = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha0)
  · by_cases hb0 : b % q = 0
    · exact Or.inr (Nat.dvd_of_mod_eq_zero hb0)
    · exfalso
      exact hfin ⟨a % q, Nat.mod_lt a hpos⟩ ⟨b % q, Nat.mod_lt b hpos⟩ ha0 hb0 hm

theorem not_dvd_of_mod_ne_zero {q x : Nat} (h : x % q ≠ 0) : ¬ (q ∣ x) := by
  intro hd
  exact h (Nat.mod_eq_zero_of_dvd hd)

/-! ## Shared Law 3: `FoldInvariant` -/

theorem fold_preserves_inv {α : Type} (P : α → Prop)
    (ops : List (α → α)) (hops : ∀ f ∈ ops, ∀ x : α, P x → P (f x))
    (x : α) (hx : P x) : P (foldOps ops x) := by
  unfold foldOps
  induction ops generalizing x with
  | nil => exact hx
  | cons f rest ih =>
    simp only [List.foldl_cons]
    have hf : ∀ y : α, P y → P (f y) := hops f (List.mem_cons_self ..)
    have hr : ∀ g ∈ rest, ∀ y : α, P y → P (g y) :=
      fun g hg => hops g (List.mem_cons_of_mem f hg)
    exact ih hr (f x) (hf x hx)

def TailZero (k : Nat) (v : Nat → Nat) : Prop :=
  ∀ j : Nat, k ≤ j → v j = 0

theorem fold_preserves_tail_zero (k : Nat)
    (ops : List ((Nat → Nat) → (Nat → Nat)))
    (hops : ∀ f ∈ ops, ∀ v : Nat → Nat, TailZero k v → TailZero k (f v))
    (v : Nat → Nat) (hv : TailZero k v) :
    TailZero k (foldOps ops v) :=
  fold_preserves_inv (TailZero k) ops hops v hv

theorem fold_zero_skip_mod (xs : List Nat) (M : Nat) :
    (xs ++ [0]).foldl (fun a b => (a + b) % M) 0 =
    xs.foldl (fun a b => (a + b) % M) 0 % M := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_zero]

/-! ## Typed Stratum Contract: `VerifiedStratum` -/

structure VerifiedStratum where
  name : String
  α : Type
  op : α → α
  inv : α → Prop
  preserves : ∀ x : α, inv x → inv (op x)
  negWitness : α
  negBreaks : ¬ inv negWitness

end DTBRCore
