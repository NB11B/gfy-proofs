import DTBRCore
import Stage5SharpSATDAGBounds
import Stage5IP2HalfCutLB
import Stage5IP2Orthogonality

/-!
# Stage5LindseyLemma

Exact integer **Lindsey's Lemma / Cauchy–Schwarz Discrepancy Bound** for `IP2_k`:

  `(∑_{a ∈ A, b ∈ B} χ(⟨a, b⟩))² ≤ |A| · |B| · 2^k`

Proved purely in `Int` directly on top of `walshSum_diag` and `walshSum_offdiag`.
Zero Mathlib, zero `sorry`, zero floats, zero RNG.
-/

namespace Stage5LindseyLemma

open Stage5SharpSATDAGBounds Stage5IP2HalfCutLB Stage5IP2Orthogonality

/-- Exact integer sum of `f` over a list `xs`. -/
def sumMap {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: rest => f x + sumMap f rest

theorem sumMap_nonneg {α : Type} (f : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumMap f xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons x rest ih =>
    unfold sumMap
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumMap_const {α : Type} (c : Int) (xs : List α) :
    sumMap (fun _ => c) xs = c * (xs.length : Int) := by
  induction xs with
  | nil => simp [sumMap]
  | cons _ rest ih =>
    simp only [sumMap, ih, List.length_cons]
    grind

theorem sumMap_add {α : Type} (f g : α → Int) (xs : List α) :
    sumMap (fun x => f x + g x) xs = sumMap f xs + sumMap g xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons _ _ ih => simp only [sumMap, ih]; omega

theorem sumMap_mul_left {α : Type} (c : Int) (f : α → Int) (xs : List α) :
    sumMap (fun x => c * f x) xs = c * sumMap f xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons _ _ ih => simp only [sumMap, ih]; grind

theorem sumMap_swap {α β : Type} (f : α → β → Int) (xs : List α) (ys : List β) :
    sumMap (fun x => sumMap (fun y => f x y) ys) xs =
    sumMap (fun y => sumMap (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    simp only [sumMap]
    induction ys with
    | nil => rfl
    | cons _ _ ihy => simp only [sumMap]; rw [← ihy]; omega
  | cons x rest ih =>
    simp only [sumMap, ih, sumMap_add]

theorem sumMap_congr {α : Type} (f g : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : sumMap f xs = sumMap g xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumMap, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hp : 0 ≤ -a := by omega
    have hm := Int.mul_nonneg hp hp
    rwa [Int.neg_mul_neg] at hm

/-- **Exact Integer Cauchy–Schwarz on `List`:** `(∑ f)² ≤ |xs| · ∑ f²`. -/
theorem sq_sum_le_len_mul_sum_sq {α : Type} (f : α → Int) (xs : List α) :
    sumMap f xs * sumMap f xs ≤ (xs.length : Int) * sumMap (fun x => f x * f x) xs := by
  induction xs with
  | nil => simp [sumMap]
  | cons x rest ih =>
    simp only [sumMap, List.length_cons]
    have hdiff_nn : 0 ≤ sumMap (fun y => (f x - f y) * (f x - f y)) rest :=
      sumMap_nonneg _ rest (fun y _ => sq_nonneg (f x - f y))
    have hexpand : sumMap (fun y => (f x - f y) * (f x - f y)) rest =
        (rest.length : Int) * (f x * f x) - 2 * f x * sumMap f rest + sumMap (fun y => f y * f y) rest := by
      have hc : ∀ y, (f x - f y) * (f x - f y) = (f x * f x) + ((-2 * f x) * f y + f y * f y) := by
        intro y; grind
      rw [sumMap_congr _ _ rest (fun y _ => hc y), sumMap_add, sumMap_add, sumMap_const, sumMap_mul_left]
      grind
    rw [hexpand] at hdiff_nn
    grind

/-- Row sum `∑_{b ∈ B} χ(⟨a, b⟩)`. -/
def rowSum (B : List (List Bool)) (a : List Bool) : Int :=
  sumMap (fun b => chi (ip2 a b)) B

/-- Rectangular sign sum `∑_{a ∈ A, b ∈ B} χ(⟨a, b⟩)`. -/
def rectSum (A B : List (List Bool)) : Int :=
  sumMap (rowSum B) A

/-- Exact Parseval identity via `walshSum_diag` & `walshSum_offdiag`:
    for any duplicate-free `B` of length-`k` bitstrings,
    `∑_{x ∈ {0,1}^k} (rowSum B x)² = |B| · 2^k`. -/
theorem parseval_rowSum_sq (k : Nat) (B : List (List Bool))
    (hnd : B.Nodup) (hlen : ∀ b ∈ B, b.length = k) :
    sumMap (fun x => rowSum B x * rowSum B x) (allAssigns k) =
    (B.length : Int) * (2 : Int) ^ k := by
  have hexp : ∀ x, rowSum B x * rowSum B x =
      sumMap (fun b1 => sumMap (fun b2 => chi (xor (ip2 x b1) (ip2 x b2))) B) B := by
    intro x
    unfold rowSum
    have hmul : ∀ c, c * sumMap (fun b => chi (ip2 x b)) B =
        sumMap (fun b => c * chi (ip2 x b)) B := fun c => (sumMap_mul_left c _ B).symm
    have hrow : sumMap (fun b1 => chi (ip2 x b1)) B * sumMap (fun b2 => chi (ip2 x b2)) B =
        sumMap (fun b1 => chi (ip2 x b1) * sumMap (fun b2 => chi (ip2 x b2)) B) B := by
      have : ∀ (s : Int) (ys : List (List Bool)),
          sumMap (fun b1 => chi (ip2 x b1)) ys * s =
          sumMap (fun b1 => chi (ip2 x b1) * s) ys := by
        intro s ys
        induction ys with
        | nil => simp [sumMap]
        | cons _ _ ih => simp only [sumMap]; rw [Int.add_mul, ih]
      exact this _ B
    rw [hrow]
    apply sumMap_congr
    intro b1 _
    rw [hmul]
    apply sumMap_congr
    intro b2 _
    exact (chi_xor (ip2 x b1) (ip2 x b2)).symm
  rw [sumMap_congr _ _ (allAssigns k) (fun x _ => hexp x)]
  rw [sumMap_swap]
  have hswap2 : ∀ b1 ∈ B,
      sumMap (fun x => sumMap (fun b2 => chi (xor (ip2 x b1) (ip2 x b2))) B) (allAssigns k) =
      sumMap (fun b2 => walshSum b1 b2 (allAssigns k)) B := by
    intro b1 _
    rw [sumMap_swap]
    apply sumMap_congr
    intro b2 _
    have hws : ∀ xs : List (List Bool),
        sumMap (fun x => chi (xor (ip2 x b1) (ip2 x b2))) xs = walshSum b1 b2 xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x rest ih => simp only [sumMap, walshSum, ih]
    exact hws (allAssigns k)
  rw [sumMap_congr _ _ B hswap2]
  have hinner : ∀ (xs : List (List Bool)), xs.Nodup → (∀ b ∈ xs, b.length = k) →
      ∀ b1 ∈ xs, sumMap (fun b2 => walshSum b1 b2 (allAssigns k)) xs = (2 : Int) ^ k := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h; cases h
    | cons y rest ih =>
      intro hndy hleny b1 hb1
      rw [List.nodup_cons] at hndy
      rcases List.mem_cons.mp hb1 with rfl | hb1r
      · simp only [sumMap]
        rw [walshSum_diag k b1]
        have hzero : sumMap (fun b2 => walshSum b1 b2 (allAssigns k)) rest = 0 := by
          have : ∀ b2 ∈ rest, walshSum b1 b2 (allAssigns k) = 0 := fun b2 hb2 =>
            walshSum_offdiag k b1 b2 (hleny b1 List.mem_cons_self)
              (hleny b2 (List.mem_cons_of_mem b1 hb2)) (fun heq => hndy.1 (heq ▸ hb2))
          rw [sumMap_congr _ (fun _ => 0) rest this, sumMap_const]
          simp
        omega
      · simp only [sumMap]
        have hz : walshSum b1 y (allAssigns k) = 0 :=
          walshSum_offdiag k b1 y (hleny b1 hb1) (hleny y List.mem_cons_self)
            (fun heq => hndy.1 (heq ▸ hb1r))
        rw [hz, Int.zero_add]
        exact ih hndy.2 (fun b hb => hleny b (List.mem_cons_of_mem y hb)) b1 hb1r
  rw [sumMap_congr _ (fun _ => (2 : Int) ^ k) B (hinner B hnd hlen), sumMap_const]
  grind

/-- Non-negative subset energy monotonicity: summing `(rowSum B x)²` over a `Nodup` subset `A ⊆ allAssigns k`
    is at most summing over all of `allAssigns k`. -/
private theorem sumMap_sq_subset_le :
    ∀ (xs ys : List (List Bool)) (g : List Bool → Int),
      xs.Nodup → (∀ a ∈ xs, a ∈ ys) → (∀ y ∈ ys, 0 ≤ g y) →
      sumMap g xs ≤ sumMap g ys
  | [], ys, g, _, _, hnn => sumMap_nonneg g ys hnn
  | x :: rest, ys, g, hnd, hsub, hnn => by
    rw [List.nodup_cons] at hnd
    have hx_mem : x ∈ ys := hsub x List.mem_cons_self
    have hsplit : sumMap g ys = g x + sumMap g (ys.erase x) := by
      clear hnd hsub hnn rest
      induction ys with
      | nil => cases hx_mem
      | cons y yrest ih =>
        by_cases hxy : y = x
        · subst hxy
          simp [sumMap]
        · have hne : (y == x) = false := beq_false_of_ne hxy
          have hx_r : x ∈ yrest := by
            rcases List.mem_cons.mp hx_mem with rfl | hr
            · exact absurd rfl hxy
            · exact hr
          rw [List.erase_cons_tail (by simp [hne])]
          simp only [sumMap, ih hx_r]
          omega
    rw [hsplit]
    simp only [sumMap]
    have hrest_sub : ∀ a ∈ rest, a ∈ ys.erase x := by
      intro a ha
      have hne : a ≠ x := fun heq => hnd.1 (heq ▸ ha)
      exact (List.mem_erase_of_ne hne).mpr (hsub a (List.mem_cons_of_mem x ha))
    have hrest_nn : ∀ y ∈ ys.erase x, 0 ≤ g y := fun y hy => hnn y (List.mem_of_mem_erase hy)
    have hrec := sumMap_sq_subset_le rest (ys.erase x) g hnd.2 hrest_sub hrest_nn
    omega

/-- **Lindsey's Lemma (Exact Pure-`Int` Discrepancy Bound for `IP2_k`):**
    For any duplicate-free subsets `A, B ⊆ {0, 1}^k`,
    `(∑_{a ∈ A, b ∈ B} χ(⟨a, b⟩))² ≤ |A| · |B| · 2^k`. -/
theorem lindsey_lemma (k : Nat) (A B : List (List Bool))
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hlenA : ∀ a ∈ A, a.length = k) (hlenB : ∀ b ∈ B, b.length = k) :
    rectSum A B * rectSum A B ≤ (A.length : Int) * (B.length : Int) * (2 : Int) ^ k := by
  have hcs := sq_sum_le_len_mul_sum_sq (rowSum B) A
  have hsubA : ∀ a ∈ A, a ∈ allAssigns k := fun a ha => mem_allAssigns_of_length k a (hlenA a ha)
  have hle_all : sumMap (fun x => rowSum B x * rowSum B x) A ≤
      sumMap (fun x => rowSum B x * rowSum B x) (allAssigns k) :=
    sumMap_sq_subset_le A (allAssigns k) (fun x => rowSum B x * rowSum B x) hndA hsubA
      (fun x _ => sq_nonneg (rowSum B x))
  rw [parseval_rowSum_sq k B hndB hlenB] at hle_all
  have hmul : (A.length : Int) * sumMap (fun x => rowSum B x * rowSum B x) A ≤
      (A.length : Int) * ((B.length : Int) * (2 : Int) ^ k) :=
    Int.mul_le_mul_of_nonneg_left hle_all (Int.natCast_nonneg _)
  unfold rectSum
  grind

/-- Concrete verified **`k = 2`** Lindsey discrepancy witness: `A = {[true,false],[false,true]}`, `B = {[true,true],[false,false]}`. -/
theorem lindsey_witness_k2 :
    let A := [[true, false], [false, true]]
    let B := [[true, true], [false, false]]
    rectSum A B * rectSum A B ≤ (A.length : Int) * (B.length : Int) * (2 : Int) ^ 2 :=
  lindsey_lemma 2 [[true, false], [false, true]] [[true, true], [false, false]]
    (by decide) (by decide) (by decide) (by decide)

end Stage5LindseyLemma
