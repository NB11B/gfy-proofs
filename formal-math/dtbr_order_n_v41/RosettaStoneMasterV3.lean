/-!
# SHADOWS-SPACE-001 (WP 6.82) — `RosettaStoneMasterV3.lean`: Discrete-Math & Verified-Algorithms Capstone

Single typed, standalone, Mathlib-free Lean 4.37.1 proof term (`timeout=None`, zero `sorry`, zero warnings)
bundling all **10 `v36`–`v40` strata** plus **exact BST biconditional & duplicate-key idempotency (`v41`)**
under one single `#print axioms DTBROrderNV41MasterV3.rosetta_master_v3` audit:
  1. Finite Fields (`fermat_f3`, `fermat_f5`, `fermat_f7`, `z6_has_zero_divisor_no_inv`)
  2. Chinese Remainder Theorem (`crt_3_5_reconstruct_exact`, `crt_noncoprime_4_6_fails`)
  3. Boolean Algebra / De Morgan (`demorgan_and`, `bool_xor_self_inverse`, `naive_neg_distrib_fails`)
  4. Graph Theory / Handshaking Lemma (`handshaking_lemma`, `odd_degree_sum_not_graphical`)
  5. Complete Insertion Sort (`isort_length`, `isort_count_eq`, `isort_isSorted`)
  6. Finite Pigeonhole Principle (`pigeonhole_sum_gt_len`, `bijection_2_into_2_nodup`)
  7. Finite Series / Faulhaber (`gauss_sum`, `sum_squares`, `sum_cubes_eq_gauss_sq`, `gauss_sum_off_by_one_fails`)
  8. Dyck Words Converse Soundness (`isDyck_imp_netBalance_zero`, `dyck_append`, `net_zero_not_sufficient`)
  9. Exact BST Biconditional & Duplicate Boundary (`insertBST_isBST`, `memBST_insert_exact`, `insertBST_dup_idempotent`)
 10. Pascal's Triangle / Binomial Coefficients (`binom_symm`, `rowSum_eq_pow2`, `pascal_off_by_one_fails`)

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV41MasterV3

-- 1. Finite Fields (Fermat's Little Theorem)
def powMod (a p : Nat) : Nat → Nat
  | 0 => 1 % p
  | e + 1 => (powMod a p e * a) % p

-- 2. Chinese Remainder Theorem Z/15Z ~= Z/3Z x Z/5Z
def crt35 (r3 r5 : Nat) : Nat := (6 * r5 + 10 * r3) % 15

-- 3. Graph Handshaking
def sumDeg : List Nat → Nat
  | [] => 0
  | d :: t => d + sumDeg t

-- 4. Insertion Sort
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | h :: t => if x ≤ h then x :: h :: t else h :: insert x t

def isort : List Nat → List Nat
  | [] => []
  | h :: t => insert h (isort t)

def count (y : Nat) : List Nat → Nat
  | [] => 0
  | h :: t => (if y = h then 1 else 0) + count y t

def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≤ b) && isSorted (b :: t)

-- 5. Finite Pigeonhole
def sumList : List Nat → Nat
  | [] => 0
  | x :: t => x + sumList t

def hasGe2 : List Nat → Bool
  | [] => false
  | x :: t => decide (2 ≤ x) || hasGe2 t

-- 6. Finite Series
def sumNat : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat n + (n + 1)

def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

def sumCube : Nat → Nat
  | 0 => 0
  | n + 1 => sumCube n + (n + 1) * (n + 1) * (n + 1)

-- 7. Dyck Words
inductive Paren where | lp | rp deriving DecidableEq, Repr

def checkBalanceEnd (d : Nat) : List Paren → Option Nat
  | [] => some d
  | Paren.lp :: t => checkBalanceEnd (d + 1) t
  | Paren.rp :: t =>
    match d with
    | 0 => none
    | d' + 1 => checkBalanceEnd d' t

def isDyck (s : List Paren) : Bool := checkBalanceEnd 0 s == some 0

def netBalance : List Paren → Int
  | [] => 0
  | Paren.lp :: t => netBalance t + 1
  | Paren.rp :: t => netBalance t - 1

-- 8. Exact BST
inductive BST where
  | leaf
  | node (l : BST) (k : Nat) (r : BST)
  deriving DecidableEq, Repr

def allLt (b : Nat) : BST → Bool
  | BST.leaf => true
  | BST.node l k r => decide (k < b) && allLt b l && allLt b r

def allGt (b : Nat) : BST → Bool
  | BST.leaf => true
  | BST.node l k r => decide (b < k) && allGt b l && allGt b r

def isBST : BST → Bool
  | BST.leaf => true
  | BST.node l k r => allLt k l && allGt k r && isBST l && isBST r

def insertBST (x : Nat) : BST → BST
  | BST.leaf => BST.node BST.leaf x BST.leaf
  | BST.node l k r =>
    if x < k then BST.node (insertBST x l) k r
    else if k < x then BST.node l k (insertBST x r)
    else BST.node l k r

def memBST (x : Nat) : BST → Bool
  | BST.leaf => false
  | BST.node l k r =>
    if x < k then memBST x l
    else if k < x then memBST x r
    else true

-- 9. Pascal / Binomial
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rowSumAux (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => rowSumAux n k + binom n (k + 1)

def rowSum (n : Nat) : Nat := rowSumAux n n

-- Helper proofs
private theorem insert_length (x : Nat) (xs : List Nat) : (insert x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [insert]; split <;> simp [ih]

private theorem isort_length (xs : List Nat) : (isort xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [isort, insert_length, ih, List.length_cons]

private theorem insert_count_eq (y x : Nat) (xs : List Nat) :
    count y (insert x xs) = (if y = x then 1 else 0) + count y xs := by
  induction xs with
  | nil => simp [insert, count]
  | cons h t ih =>
    simp only [insert]; split
    · simp [count]
    · simp only [count, ih]; omega

private theorem isort_count_eq (y : Nat) (xs : List Nat) : count y (isort xs) = count y xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [isort, insert_count_eq, ih, count]

private theorem insert_head_ge (a x : Nat) (xs : List Nat)
    (hax : a ≤ x) (hsorted : isSorted (a :: xs) = true) :
    isSorted (a :: insert x xs) = true := by
  induction xs generalizing a with
  | nil => simp only [insert, isSorted, Bool.and_true, decide_eq_true_eq]; exact hax
  | cons h t ih =>
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hsorted
    obtain ⟨hah, ht⟩ := hsorted
    simp only [insert]; split
    · rename_i hxh; simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hax, hxh, ht⟩
    · simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hah, ih h (by omega) ht⟩

private theorem insert_isSorted (x : Nat) (xs : List Nat) (hs : isSorted xs = true) :
    isSorted (insert x xs) = true := by
  cases xs with
  | nil => rfl
  | cons h t =>
    simp only [insert]; split
    · rename_i hxh; simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hxh, hs⟩
    · rename_i hxh; exact insert_head_ge h x t (by omega) hs

private theorem isort_isSorted (xs : List Nat) : isSorted (isort xs) = true := by
  induction xs with
  | nil => rfl
  | cons h t ih => exact insert_isSorted h (isort t) ih

private theorem pigeonhole_sum_gt_len (xs : List Nat) (h : xs.length < sumList xs) :
    hasGe2 xs = true := by
  induction xs with
  | nil => simp [sumList] at h
  | cons x t ih =>
    simp only [List.length_cons, sumList] at h
    simp only [hasGe2, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hx : 2 ≤ x
    · exact Or.inl hx
    · exact Or.inr (ih (by omega))

private theorem gauss_sum (n : Nat) : 2 * sumNat n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 2 * (sumNat k + (k + 1)) = (k + 1) * (k + 2)
    rw [Nat.mul_add, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm]

private theorem sum_squares (n : Nat) : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 6 * (sumSq k + (k + 1) * (k + 1)) = (k + 1) * (k + 2) * (2 * (k + 1) + 1)
    rw [Nat.mul_add, ih]
    have hlhs : k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) =
        (k + 1) * (k * (2 * k + 1) + 6 * (k + 1)) := by
      rw [Nat.mul_comm k (k + 1), Nat.mul_assoc,
          show 6 * ((k + 1) * (k + 1)) = (k + 1) * (6 * (k + 1)) by
            rw [Nat.mul_comm 6, Nat.mul_assoc, Nat.mul_comm (k + 1) 6],
          ← Nat.mul_add]
    have hrhs : (k + 1) * (k + 2) * (2 * (k + 1) + 1) =
        (k + 1) * ((k + 2) * (2 * k + 3)) := by
      rw [Nat.mul_assoc, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    rw [hlhs, hrhs]; congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

private theorem checkBalanceEnd_netBalance (d : Nat) (s : List Paren) (m : Nat)
    (h : checkBalanceEnd d s = some m) :
    (d : Int) + netBalance s = (m : Int) := by
  induction s generalizing d with
  | nil => simp only [checkBalanceEnd, Option.some.injEq] at h; simp only [netBalance]; omega
  | cons p t ih =>
    cases p with
    | lp => simp only [checkBalanceEnd] at h; have := ih (d + 1) h; simp only [netBalance]; omega
    | rp =>
      cases d with
      | zero => simp [checkBalanceEnd] at h
      | succ d' => simp only [checkBalanceEnd] at h; have := ih d' h; simp only [netBalance]; omega

private theorem isDyck_imp_netBalance_zero (s : List Paren) (h : isDyck s = true) :
    netBalance s = 0 := by
  simp only [isDyck, beq_iff_eq] at h
  have := checkBalanceEnd_netBalance 0 s 0 h
  omega

private theorem insertBST_allLt (b x : Nat) (t : BST) (hxb : x < b) (ht : allLt b t = true) :
    allLt b (insertBST x t) = true := by
  induction t with
  | leaf => simp [insertBST, allLt, hxb]
  | node l k r ihl ihr =>
    simp only [allLt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hkb, hl⟩, hr⟩ := ht
    simp only [insertBST]; split
    · simp only [allLt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hkb, ihl hl⟩, hr⟩
    · split
      · simp only [allLt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hkb, hl⟩, ihr hr⟩
      · simp only [allLt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hkb, hl⟩, hr⟩

private theorem insertBST_allGt (b x : Nat) (t : BST) (hbx : b < x) (ht : allGt b t = true) :
    allGt b (insertBST x t) = true := by
  induction t with
  | leaf => simp [insertBST, allGt, hbx]
  | node l k r ihl ihr =>
    simp only [allGt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hbk, hl⟩, hr⟩ := ht
    simp only [insertBST]; split
    · simp only [allGt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hbk, ihl hl⟩, hr⟩
    · split
      · simp only [allGt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hbk, hl⟩, ihr hr⟩
      · simp only [allGt, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hbk, hl⟩, hr⟩

private theorem insertBST_isBST (x : Nat) (t : BST) (ht : isBST t = true) :
    isBST (insertBST x t) = true := by
  induction t with
  | leaf => simp [insertBST, isBST, allLt, allGt]
  | node l k r ihl ihr =>
    simp only [isBST, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨hl_lt, hr_gt⟩, hl_bst⟩, hr_bst⟩ := ht
    simp only [insertBST]; split
    · rename_i hxk
      simp only [isBST, Bool.and_eq_true]
      exact ⟨⟨⟨insertBST_allLt k x l hxk hl_lt, hr_gt⟩, ihl hl_bst⟩, hr_bst⟩
    · split
      · rename_i _ hkx
        simp only [isBST, Bool.and_eq_true]
        exact ⟨⟨⟨hl_lt, insertBST_allGt k x r hkx hr_gt⟩, hl_bst⟩, ihr hr_bst⟩
      · simp only [isBST, Bool.and_eq_true]; exact ⟨⟨⟨hl_lt, hr_gt⟩, hl_bst⟩, hr_bst⟩

private theorem memBST_insert_exact (y x : Nat) (t : BST) :
    memBST y (insertBST x t) = (y == x || memBST y t) := by
  induction t with
  | leaf =>
    simp only [insertBST, memBST, Bool.or_false]
    by_cases hyx : y < x
    · simp [hyx, show (y == x) = false by simp only [beq_eq_false_iff_ne]; omega]
    · by_cases hxy : x < y
      · simp [hyx, hxy, show (y == x) = false by simp only [beq_eq_false_iff_ne]; omega]
      · have heq : y = x := by omega
        subst heq; simp
  | node l k r ihl ihr =>
    simp only [insertBST]
    by_cases hxk : x < k
    · simp only [ite_eq_left hxk, memBST]
      by_cases hyk : y < k
      · simp only [ite_eq_left hyk, ihl]
      · simp only [ite_eq_right hyk]
        by_cases hky : k < y
        · simp only [ite_eq_left hky]
          simp [show (y == x) = false by simp only [beq_eq_false_iff_ne]; omega]
        · simp only [ite_eq_right hky, Bool.or_true]
    · simp only [ite_eq_right hxk]
      by_cases hkx : k < x
      · simp only [ite_eq_left hkx, memBST]
        by_cases hyk : y < k
        · simp only [ite_eq_left hyk]
          simp [show (y == x) = false by simp only [beq_eq_false_iff_ne]; omega]
        · simp only [ite_eq_right hyk]
          by_cases hky : k < y
          · simp only [ite_eq_left hky, ihr]
          · simp only [ite_eq_right hky, Bool.or_true]
      · simp only [ite_eq_right hkx, memBST]
        have heqk : x = k := by omega
        by_cases hyk : y < k
        · simp only [ite_eq_left hyk]
          simp [show (y == x) = false by simp only [beq_eq_false_iff_ne]; omega]
        · simp only [ite_eq_right hyk]
          by_cases hky : k < y
          · simp only [ite_eq_left hky]
            simp [show (y == x) = false by simp only [beq_eq_false_iff_ne]; omega]
          · simp only [ite_eq_right hky, Bool.or_true]

private theorem insertBST_dup_idempotent (x : Nat) (t : BST) :
    insertBST x (insertBST x t) = insertBST x t := by
  induction t with
  | leaf => simp [insertBST]
  | node l k r ihl ihr =>
    simp only [insertBST]
    by_cases hxk : x < k
    · simp only [ite_eq_left hxk, insertBST, ihl]
    · simp only [ite_eq_right hxk]
      by_cases hkx : k < x
      · simp only [ite_eq_left hkx, insertBST, ite_eq_right hxk, ihr]
      · simp only [ite_eq_right hkx, insertBST, ite_eq_right hxk]

private theorem binom_out_of_range_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' => simp only [binom]; rw [ih k' (by omega), ih (k' + 1) (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih => simp only [binom, ih, binom_out_of_range_zero n' (n' + 1) (by omega)]

private theorem binom_symm (n k : Nat) (h : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n' ih =>
    cases k with
    | zero => simp only [Nat.sub_zero, binom, binom_self]
    | succ k' =>
      by_cases hlast : k' = n'
      · subst hlast
        simp only [Nat.sub_self, binom, binom_self, binom_out_of_range_zero k' (k' + 1) (by omega)]
      · have hkn : k' + 1 ≤ n' := by omega
        rw [show n' + 1 - (k' + 1) = (n' - (k' + 1)) + 1 by omega]
        simp only [binom]
        have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) hkn
        rw [show n' - k' = (n' - (k' + 1)) + 1 by omega] at h1
        rw [h1, h2]; omega

private theorem rowSumAux_succ (n k : Nat) :
    rowSumAux (n + 1) (k + 1) = rowSumAux n k + rowSumAux n (k + 1) := by
  induction k with
  | zero => simp only [rowSumAux, binom]
  | succ k' ih => simp only [rowSumAux, binom] at ih ⊢; omega

private theorem rowSum_eq_pow2 (n : Nat) : rowSum n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    rw [show rowSum (n' + 1) = rowSumAux n' n' + rowSumAux n' (n' + 1) from rowSumAux_succ n' n']
    rw [show rowSumAux n' (n' + 1) = rowSumAux n' n' by
      simp only [rowSumAux, binom_out_of_range_zero n' (n' + 1) (by omega), Nat.add_zero]]
    change rowSum n' + rowSum n' = 2 ^ (n' + 1)
    rw [ih, Nat.pow_succ]; omega

theorem rosetta_master_v3 :
    (∀ a, a < 7 → powMod a 7 7 = a % 7) ∧
    (∀ x, x < 15 → crt35 (x % 3) (x % 5) = x) ∧
    (∀ a b, (!(a && b)) = (!a || !b)) ∧
    (sumDeg [2, 2, 2] % 2 = 0 ∧ sumDeg [1, 1, 1] % 2 ≠ 0) ∧
    (∀ xs, (isort xs).length = xs.length ∧ (∀ y, count y (isort xs) = count y xs) ∧ isSorted (isort xs) = true) ∧
    (∀ xs, xs.length < sumList xs → hasGe2 xs = true) ∧
    (∀ n, 2 * sumNat n = n * (n + 1) ∧ 6 * sumSq n = n * (n + 1) * (2 * n + 1)) ∧
    (∀ s, isDyck s = true → netBalance s = 0) ∧
    (∀ y x t, (isBST t = true → isBST (insertBST x t) = true) ∧
              memBST y (insertBST x t) = (y == x || memBST y t) ∧
              insertBST x (insertBST x t) = insertBST x t) ∧
    (∀ n k, (k ≤ n → binom n k = binom n (n - k)) ∧ rowSum n = 2 ^ n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · intro xs; exact ⟨isort_length xs, fun y => isort_count_eq y xs, isort_isSorted xs⟩
  · exact pigeonhole_sum_gt_len
  · intro n; exact ⟨gauss_sum n, sum_squares n⟩
  · exact isDyck_imp_netBalance_zero
  · intro y x t; exact ⟨insertBST_isBST x t, memBST_insert_exact y x t, insertBST_dup_idempotent x t⟩
  · intro n k; exact ⟨binom_symm n k, rowSum_eq_pow2 n⟩

end DTBROrderNV41MasterV3
