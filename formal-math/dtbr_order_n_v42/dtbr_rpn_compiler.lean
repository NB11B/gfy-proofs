/-!
# SHADOWS-SPACE-001 (WP 6.85) — Stack / RPN Arithmetic Evaluator Correctness (`dtbr_order_n_v42`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `exec_append`: exact sequential composition law for stack machine execution.
  2. `exec_compile_exact`: `exec (compile e) st = some (eval e :: st)` (full compiler correctness!).
  3. `compile_correct`: `exec (compile e) [] = some [eval e]`.
  4. `stack_underflow_refuted`: negative control `exec [Instr.iAdd] [5] = none`.
  5. `empty_stack_mul_refuted`: negative control `exec [Instr.iMul] [] = none`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV42RPN

inductive Expr where
  | lit (n : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving DecidableEq, Repr

def eval : Expr → Nat
  | Expr.lit n => n
  | Expr.add a b => eval a + eval b
  | Expr.mul a b => eval a * eval b

inductive Instr where
  | push (n : Nat)
  | iAdd
  | iMul
  deriving DecidableEq, Repr

def exec : List Instr → List Nat → Option (List Nat)
  | [], st => some st
  | Instr.push n :: rest, st => exec rest (n :: st)
  | Instr.iAdd :: rest, b :: a :: st => exec rest ((a + b) :: st)
  | Instr.iMul :: rest, b :: a :: st => exec rest ((a * b) :: st)
  | _, _ => none

def compile : Expr → List Instr
  | Expr.lit n => [Instr.push n]
  | Expr.add a b => compile a ++ compile b ++ [Instr.iAdd]
  | Expr.mul a b => compile a ++ compile b ++ [Instr.iMul]

theorem exec_append (p q : List Instr) (st st' : List Nat)
    (hp : exec p st = some st') :
    exec (p ++ q) st = exec q st' := by
  induction p generalizing st with
  | nil =>
    simp only [exec, Option.some.injEq] at hp
    simp [hp]
  | cons instr rest ih =>
    cases instr with
    | push n =>
      simp only [exec, List.cons_append] at hp ⊢
      exact ih (n :: st) hp
    | iAdd =>
      cases st with
      | nil => simp [exec] at hp
      | cons b st1 =>
        cases st1 with
        | nil => simp [exec] at hp
        | cons a st2 =>
          simp only [exec, List.cons_append] at hp ⊢
          exact ih ((a + b) :: st2) hp
    | iMul =>
      cases st with
      | nil => simp [exec] at hp
      | cons b st1 =>
        cases st1 with
        | nil => simp [exec] at hp
        | cons a st2 =>
          simp only [exec, List.cons_append] at hp ⊢
          exact ih ((a * b) :: st2) hp

theorem exec_compile_exact (e : Expr) (st : List Nat) :
    exec (compile e) st = some (eval e :: st) := by
  induction e generalizing st with
  | lit n => rfl
  | add a b iha ihb =>
    simp only [compile, eval, List.append_assoc]
    rw [exec_append (compile a) (compile b ++ [Instr.iAdd]) st (eval a :: st) (iha st)]
    rw [exec_append (compile b) [Instr.iAdd] (eval a :: st) (eval b :: eval a :: st) (ihb (eval a :: st))]
    rfl
  | mul a b iha ihb =>
    simp only [compile, eval, List.append_assoc]
    rw [exec_append (compile a) (compile b ++ [Instr.iMul]) st (eval a :: st) (iha st)]
    rw [exec_append (compile b) [Instr.iMul] (eval a :: st) (eval b :: eval a :: st) (ihb (eval a :: st))]
    rfl

theorem compile_correct (e : Expr) :
    exec (compile e) [] = some [eval e] := by
  exact exec_compile_exact e []

theorem stack_underflow_refuted :
    exec [Instr.iAdd] [5] = none := by
  decide

theorem empty_stack_mul_refuted :
    exec [Instr.iMul] [] = none := by
  decide

end DTBROrderNV42RPN
