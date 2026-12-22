import DTBRCore

/-!
# AdapterFold — Real `FoldInvariant` Specializations Importing `DTBRCore`

Derives arbitrary `n`-lane prefix tail-zero preservation, monotonic bit-cost bound preservation,
and sparse CSR zero-skip modular sum soundness directly from `DTBRCore`!
-/

namespace AdapterFold

open DTBRCore

theorem prefix_chain_inherits_tail_zero (k : Nat)
    (ops : List ((Nat → Nat) → (Nat → Nat)))
    (hops : ∀ f ∈ ops, ∀ v : Nat → Nat, TailZero k v → TailZero k (f v))
    (v : Nat → Nat) (hv : TailZero k v) :
    TailZero k (foldOps ops v) :=
  fold_preserves_tail_zero k ops hops v hv

theorem csr_zero_skip_inherits (xs : List Nat) (M : Nat) :
    (xs ++ [0]).foldl (fun a b => (a + b) % M) 0 =
    xs.foldl (fun a b => (a + b) % M) 0 % M :=
  fold_zero_skip_mod xs M

theorem mono_step_preserves_le (B : Nat) (ops : List (Nat → Nat))
    (hops : ∀ f ∈ ops, ∀ x : Nat, x ≤ B → f x ≤ B)
    (x : Nat) (hx : x ≤ B) : foldOps ops x ≤ B :=
  fold_preserves_inv (fun y => y ≤ B) ops hops x hx

def prefixZeroStratum : VerifiedStratum where
  name := "prefix_tail_zero_k2"
  α := Nat → Nat
  op := fun v j => if j < 2 then v j + 1 else v j
  inv := TailZero 2
  preserves := fun v hv j hj => by
    have hnot : ¬ (j < 2) := by omega
    simp only [hnot, ite_false]
    exact hv j hj
  negWitness := fun _ => 1
  negBreaks := by
    intro h
    exact Nat.one_ne_zero (h 2 (by decide))

end AdapterFold
