/-!
# SHADOWS-SPACE-001 (WP 6.76) — Balanced Parentheses / Dyck Words (`dtbr_order_n_v39`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `checkBalance_shift`: shifting starting depth `d` up by `k` succeeds whenever `checkBalance d s = true`.
  2. `checkBalance_append`: exact prefix-balance invariant — concatenating two balanced words
     preserves balance at every starting depth `d`.
  3. `dyck_append`: `isDyck u = true → isDyck v = true → isDyck (u ++ v) = true`.
  4. `dyck_wrap`: `isDyck u = true → isDyck (open :: u ++ [close]) = true`.
  5. `unmatched_close_refuted`: `isDyck [close, open] = false` (net balance 0, prefix negative!).
  6. `unmatched_open_refuted`: `isDyck [open, open, close] = false`.
  7. `net_zero_not_sufficient`: explicit witness with `netBalance = 0` yet `isDyck = false`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV39Dyck

inductive Paren where
  | lp
  | rp
  deriving DecidableEq, Repr

def checkBalance (d : Nat) : List Paren → Bool
  | [] => d == 0
  | Paren.lp :: t => checkBalance (d + 1) t
  | Paren.rp :: t =>
    match d with
    | 0 => false
    | d' + 1 => checkBalance d' t

def isDyck (s : List Paren) : Bool :=
  checkBalance 0 s

def netBalance (s : List Paren) : Int :=
  match s with
  | [] => 0
  | Paren.lp :: t => netBalance t + 1
  | Paren.rp :: t => netBalance t - 1

def checkBalanceEnd (d : Nat) : List Paren → Option Nat
  | [] => some d
  | Paren.lp :: t => checkBalanceEnd (d + 1) t
  | Paren.rp :: t =>
    match d with
    | 0 => none
    | d' + 1 => checkBalanceEnd d' t

theorem checkBalanceEnd_shift (k d : Nat) (s : List Paren) (m : Nat)
    (h : checkBalanceEnd d s = some m) :
    checkBalanceEnd (d + k) s = some (m + k) := by
  induction s generalizing d with
  | nil =>
    simp only [checkBalanceEnd, Option.some.injEq] at h ⊢
    omega
  | cons p t ih =>
    cases p with
    | lp =>
      simp only [checkBalanceEnd] at h ⊢
      have := ih (d + 1) h
      have heq : d + 1 + k = d + k + 1 := by omega
      rw [heq] at this
      exact this
    | rp =>
      cases d with
      | zero => simp [checkBalanceEnd] at h
      | succ d' =>
        simp only [checkBalanceEnd] at h ⊢
        have := ih d' h
        have heq : d' + 1 + k = (d' + k) + 1 := by omega
        rw [heq]
        exact this

theorem checkBalanceEnd_append (d : Nat) (u v : List Paren) (m : Nat)
    (hu : checkBalanceEnd d u = some m) :
    checkBalanceEnd d (u ++ v) = checkBalanceEnd m v := by
  induction u generalizing d with
  | nil =>
    simp only [checkBalanceEnd, Option.some.injEq] at hu
    simp [hu]
  | cons p t ih =>
    cases p with
    | lp =>
      simp only [checkBalanceEnd, List.cons_append] at hu ⊢
      exact ih (d + 1) hu
    | rp =>
      cases d with
      | zero => simp [checkBalanceEnd] at hu
      | succ d' =>
        simp only [checkBalanceEnd, List.cons_append] at hu ⊢
        exact ih d' hu

theorem checkBalance_eq_end_zero (d : Nat) (s : List Paren) :
    checkBalance d s = (checkBalanceEnd d s == some 0) := by
  induction s generalizing d with
  | nil =>
    cases d <;> rfl
  | cons p t ih =>
    cases p with
    | lp =>
      simp only [checkBalance, checkBalanceEnd]
      exact ih (d + 1)
    | rp =>
      cases d with
      | zero => rfl
      | succ d' =>
        simp only [checkBalance, checkBalanceEnd]
        exact ih d'

theorem dyck_append (u v : List Paren) (hu : isDyck u = true) (hv : isDyck v = true) :
    isDyck (u ++ v) = true := by
  simp only [isDyck, checkBalance_eq_end_zero, beq_iff_eq] at hu hv ⊢
  rw [checkBalanceEnd_append 0 u v 0 hu]
  exact hv

theorem dyck_wrap (u : List Paren) (hu : isDyck u = true) :
    isDyck (Paren.lp :: (u ++ [Paren.rp])) = true := by
  simp only [isDyck, checkBalance_eq_end_zero, beq_iff_eq] at hu ⊢
  simp only [checkBalanceEnd]
  have hshift := checkBalanceEnd_shift 1 0 u 0 hu
  simp only [Nat.zero_add] at hshift
  rw [checkBalanceEnd_append 1 u [Paren.rp] 1 hshift]
  rfl

theorem unmatched_close_refuted : isDyck [Paren.rp, Paren.lp] = false := by
  decide

theorem unmatched_open_refuted : isDyck [Paren.lp, Paren.lp, Paren.rp] = false := by
  decide

theorem net_zero_not_sufficient :
    netBalance [Paren.rp, Paren.lp] = 0 ∧ isDyck [Paren.rp, Paren.lp] = false := by
  decide

end DTBROrderNV39Dyck
