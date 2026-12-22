import DTBRCore
namespace MinedFam109
open DTBRCore

def fstRun {S I : Type} (δ : S → I → S) : S → List I → S
  | s, [] => s
  | s, a :: as => fstRun δ (δ s a) as

theorem fst_nil {S I : Type} (δ : S → I → S) (s : S) : fstRun δ s [] = s := rfl
theorem fst_single {S I : Type} (δ : S → I → S) (s : S) (a : I) : fstRun δ s [a] = δ s a := rfl
theorem fst_append {S I : Type} (δ : S → I → S) (s : S) (xs ys : List I) :
    fstRun δ s (xs ++ ys) = fstRun δ (fstRun δ s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (δ s a)
theorem fst_assoc {S I : Type} (δ : S → I → S) (s : S) (xs ys zs : List I) :
    fstRun δ s ((xs ++ ys) ++ zs) = fstRun δ s (xs ++ (ys ++ zs)) := by
  rw [List.append_assoc]
theorem fst_comp_assoc {α : Type} (h g f : α → α) (x : α) :
    ((h ∘ g) ∘ f) x = (h ∘ (g ∘ f)) x := rfl
theorem fst_noncomm_witness :
    let f : Nat → Nat := fun x => x + 1
    let g : Nat → Nat := fun x => x * 2
    f (g 1) ≠ g (f 1) := by decide
theorem fst_mod3_run_12 : fstRun (fun s a => (s + a) % 3) 0 [1, 2, 1, 2] = 0 := by decide
theorem fst_mod3_lt (s : Nat) (a : Nat) : (s + a) % 3 < 3 := Nat.mod_lt _ (by decide)
theorem fst_mod3_empty : fstRun (fun s a => (s + a) % 3) 2 [] = 2 := rfl

def fstMod3Stratum : VerifiedStratum where
  name := "FSTMod3State"
  α := Nat
  op := fun s => (s + 1) % 3
  inv := fun s => s < 3
  preserves := fun _ _ => Nat.mod_lt _ (by decide)
  negWitness := 3
  negBreaks := by decide

end MinedFam109
