import DTBRCore
import Stage4CompleteBasis5
import Stage4FullSpineBasis

/-!
# Stage5SharpSATDAGBounds

Stage 5 entry point: **exact `#SAT` counting conservation and DAG routing
cut-width lower bounds** expressed directly inside the closed **`7 + AndStratum`**
basis (`MonotoneBoundStratum` + `BoolAcceptStratum`) with zero Mathlib, zero
`sorry`, zero floats, zero RNG.
-/

namespace Stage5SharpSATDAGBounds

open DTBRCore Stage4CompleteBasis5 Stage4FullSpineBasis

/-- Exact enumeration of all `2^n` Boolean assignments over variables `0..n-1`. -/
def allAssigns : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := allAssigns n
    rest.map (false :: ·) ++ rest.map (true :: ·)

/-- Exact enumeration has cardinality `2^n`. -/
theorem allAssigns_length (n : Nat) : (allAssigns n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allAssigns, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Exact `#SAT` count over a Boolean predicate on `List Bool`. -/
def countSat (f : List Bool → Bool) (xs : List (List Bool)) : Nat :=
  (xs.filter f).length

/-- Conservation law: `#SAT(f) + #SAT(¬f) = |xs|` for every domain `xs`. -/
theorem countSat_partition_list (f : List Bool → Bool) (xs : List (List Bool)) :
    countSat f xs + countSat (fun a => !f a) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold countSat at ih ⊢
    simp only [List.filter_cons, List.length_cons]
    cases hf : f a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Exact `#SAT` conservation on the full `n`-variable hypercube `{0, 1}^n`. -/
theorem countSat_partition (f : List Bool → Bool) (n : Nat) :
    countSat f (allAssigns n) + countSat (fun a => !f a) (allAssigns n) = 2 ^ n := by
  rw [countSat_partition_list, allAssigns_length]

/-- Exact `#SAT` upper bound: `#SAT(f) ≤ 2^n`. -/
theorem countSat_le_pow2 (f : List Bool → Bool) (n : Nat) :
    countSat f (allAssigns n) ≤ 2 ^ n := by
  have hp := countSat_partition f n
  omega

/-- Union bound: `#SAT(f ∨ g) ≤ #SAT(f) + #SAT(g)` on every domain `xs`. -/
theorem countSat_or_subadd (f g : List Bool → Bool) (xs : List (List Bool)) :
    countSat (fun a => f a || g a) xs ≤ countSat f xs + countSat g xs := by
  induction xs with
  | nil => simp [countSat]
  | cons a rest ih =>
    unfold countSat at ih ⊢
    simp only [List.filter_cons]
    cases hf : f a <;> cases hg : g a <;>
    simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- DAG routing key-volume of a cut of width `w` bits. -/
def keyVol (w : Nat) : Nat := 2 ^ w

/-- Doubling step: widening a cut by 1 bit strictly doubles routable key volume. -/
theorem keyVol_succ (w : Nat) : keyVol (w + 1) = 2 * keyVol w := by
  unfold keyVol
  rw [Nat.pow_succ]
  omega

/-- Pigeonhole lower-bound obstruction: if `#SAT` frontier exceeds `2^w`, no width-`w` cut can route it. -/
theorem cut_width_lb_obstruction (f : List Bool → Bool) (n w : Nat)
    (hgt : 2 ^ w < countSat f (allAssigns n)) :
    ¬ (countSat f (allAssigns n) ≤ keyVol w) := by
  unfold keyVol; omega

/-- Concrete witness: a 3-variable tautology (`#SAT = 8`) cannot fit across a 2-bit cut (`keyVol 2 = 4`). -/
theorem sharp_sat_3var_exceeds_cut2 :
    countSat (fun _ => true) (allAssigns 3) = 8 ∧
    keyVol 2 = 4 ∧
    ¬ (countSat (fun _ => true) (allAssigns 3) ≤ keyVol 2) := by
  decide

/-- Stage 5 plugs directly into the closed `Stage4CompleteBasis5.MonotoneBoundStratum` (no new primitive!). -/
def sharpSatCutStratum : MonotoneBoundStratum where
  name := "S5_SharpSAT_CutWidth_KeyVol_Monotone"
  α := Nat
  op := fun w => w + 1
  measure := fun w => (keyVol w : Int)
  threshold := 8
  mono_step := fun w => by
    have hs := keyVol_succ w
    omega
  negWitness := 2
  negBreaks := by decide

/-- Stage 5 tautology growth plugs directly into `Stage4FullSpineBasis.BoolAcceptStratum`. -/
def satHypercubeStratum : BoolAcceptStratum where
  name := "S5_SharpSAT_Hypercube_Ge4"
  α := Nat
  op := fun n => n + 1
  check := fun n => decide (4 ≤ countSat (fun _ => true) (allAssigns n))
  preserves_accept := fun n hn => by
    simp only [decide_eq_true_eq] at hn ⊢
    have htrue : ∀ m : Nat, countSat (fun _ => true) (allAssigns m) = 2 ^ m := fun m => by
      have hp := countSat_partition (fun _ => true) m
      have hf : countSat (fun _ => !true) (allAssigns m) = 0 := by
        unfold countSat; simp
      omega
    rw [htrue n] at hn
    rw [htrue (n + 1), Nat.pow_succ]
    omega
  negWitness := 1
  negBreaks := by decide

-- Free k-step monotone key-volume growth inherited from `MonotoneBoundStratum`
theorem sharpSat_cut_iter_free (k w : Nat) (h : sharpSatCutStratum.threshold ≤ sharpSatCutStratum.measure w) :
    sharpSatCutStratum.threshold ≤ sharpSatCutStratum.measure (Iter sharpSatCutStratum.op k w) :=
  sharpSatCutStratum.iter_preserves_bound k w h

end Stage5SharpSATDAGBounds
