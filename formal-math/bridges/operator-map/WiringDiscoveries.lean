import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic

/-!
# Mechanically Discovered Operator Wirings & Level-3 Laws

Lean 4 verification of the main findings from the exhaustive wiring enumeration
in `enumerate_wirings.py` and `analyze_wirings_and_l3.py`.

Every theorem states exactly the claim made for it.
Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace WiringDiscoveries

-- ============================================================================
-- 1. Level-1 Rational Catalog Operators (Total and Guarded Option Versions)
-- ============================================================================

def opInv   (x : ℚ) : ℚ := x⁻¹
def opHalf  (x : ℚ) : ℚ := x / 2
def opMinus (x : ℚ) : ℚ := -x
def opSqr   (x : ℚ) : ℚ := x * x

def opAdd (x y : ℚ) : ℚ := x + y
def opSub (x y : ℚ) : ℚ := x - y
def opMul (x y : ℚ) : ℚ := x * y
def opDiv (x y : ℚ) : ℚ := x / y
def opAvg (x y : ℚ) : ℚ := (x + y) / 2

def opInvOpt (x : ℚ) : Option ℚ := if x = 0 then none else some x⁻¹
def opAddOpt (x y : ℚ) : Option ℚ := some (x + y)
def opMulOpt (x y : ℚ) : Option ℚ := some (x * y)
def opDivOpt (x y : ℚ) : Option ℚ := if y = 0 then none else some (x / y)

-- ============================================================================
-- 2. Level-2 Wirings (Discovered & Recovered)
-- ============================================================================

def Diag {α β : Type} (B : α → α → β) : α → β := fun x => B x x
def Swap {α β γ : Type} (B : α → β → γ) : β → α → γ := fun y x => B x y

/-- Newly surfaced unary wiring (size 2, 1 hole): B(B(x, x), x). -/
def LeftSelfDiag {α : Type} (B : α → α → α) : α → α := fun x => B (B x x) x

/-- Guarded Option version of LeftSelfDiag. -/
def LeftSelfDiagOpt {α : Type} (B : α → α → Option α) : α → Option α :=
  fun x => (B x x).bind (fun y => B y x)

/-- Newly surfaced unary wiring (size 2, 2 holes): B1(B2(x, x), x). -/
def DiagFeed {α : Type} (B1 B2 : α → α → α) : α → α := fun x => B1 (B2 x x) x

/-- Guarded Option version of DiagFeed. -/
def DiagFeedOpt {α : Type} (B1 B2 : α → α → Option α) : α → Option α :=
  fun x => (B2 x x).bind (fun y => B1 y x)

def RightTwist {α β γ : Type} (u : β → β) (B : α → β → γ) : α → β → γ :=
  fun x y => B x (u y)

def RightTwistOpt {α β γ : Type} (u : β → Option β) (B : α → β → Option γ) : α → β → Option γ :=
  fun x y => (u y).bind (fun uy => B x uy)

def LeftTwist {α β γ : Type} (u : α → α) (B : α → β → γ) : α → β → γ :=
  fun x y => B (u x) y

def PostComp {α β γ δ : Type} (u : γ → δ) (B : α → β → γ) : α → β → δ :=
  fun x y => u (B x y)

def BothTwist {α β : Type} (u : α → α) (B : α → α → β) : α → α → β :=
  fun x y => B (u x) (u y)

def BinTrans {α : Type} (u : α → α) (B : α → α → α) : α → α → α :=
  fun x y => u (B (u x) (u y))

/-- Size-4 top genuine-synthesis binary wiring: b1(x, b1(u1(b1(y, y)), y)). -/
def Size4Twist {α : Type} (u : α → α) (B : α → α → α) : α → α → α :=
  fun x y => B x (B (u (B y y)) y)

-- ============================================================================
-- 3. Theorems on Newly Surfaced Unary Wirings: LeftSelfDiag & DiagFeed
-- ============================================================================

/-- Universal group-theoretic law behind LeftSelfDiag:
    For any group G with division B(a, b) = a * b⁻¹, LeftSelfDiag(B)(x) = x⁻¹. -/
theorem leftSelfDiag_group_inv {G : Type} [Group G] (x : G) :
    LeftSelfDiag (fun a b : G => a * b⁻¹) x = x⁻¹ := by
  simp [LeftSelfDiag]

theorem leftSelfDiag_sub_eq_minus : LeftSelfDiag opSub = opMinus := by
  funext x; simp [LeftSelfDiag, opSub, opMinus]

theorem leftSelfDiag_avg_eq_id : LeftSelfDiag opAvg = id := by
  funext x; simp [LeftSelfDiag, opAvg]

/-- Exact guarded equality including refusal at x = 0: LeftSelfDiagOpt opDivOpt = opInvOpt. -/
theorem leftSelfDiag_divOpt_eq_invOpt : LeftSelfDiagOpt opDivOpt = opInvOpt := by
  funext x
  by_cases hx : x = 0
  · subst hx; simp [LeftSelfDiagOpt, opDivOpt, opInvOpt]
  · simp [LeftSelfDiagOpt, opDivOpt, opInvOpt, hx]

/-- DiagFeed synthesizes all 5 unary targets purely from binary catalog operators. -/
theorem diagFeed_add_sub_eq_id : DiagFeed opAdd opSub = id := by
  funext x; simp [DiagFeed, opAdd, opSub]

theorem diagFeed_sub_sub_eq_minus : DiagFeed opSub opSub = opMinus := by
  funext x; simp [DiagFeed, opSub, opMinus]

theorem diagFeed_avg_sub_eq_half : DiagFeed opAvg opSub = opHalf := by
  funext x; simp [DiagFeed, opAvg, opSub, opHalf]

theorem diagFeed_mul_avg_eq_sqr : DiagFeed opMul opAvg = opSqr := by
  funext x; simp [DiagFeed, opMul, opAvg, opSqr]

theorem diagFeed_divOpt_divOpt_eq_invOpt : DiagFeedOpt opDivOpt opDivOpt = opInvOpt :=
  leftSelfDiag_divOpt_eq_invOpt

-- ============================================================================
-- 4. Binary Synthesis, Guarded Refusal Separation & Size-4 Top Wiring
-- ============================================================================

theorem rightTwist_add_minus_eq_sub : RightTwist opMinus opAdd = opSub := by
  funext x y; simp [RightTwist, opMinus, opAdd, opSub]; ring

theorem rightTwist_sub_minus_eq_add : RightTwist opMinus opSub = opAdd := by
  funext x y; simp [RightTwist, opMinus, opSub, opAdd]

theorem rightTwist_mulOpt_invOpt_eq_divOpt :
    RightTwistOpt opInvOpt opMulOpt = opDivOpt := by
  funext x y
  by_cases hy : y = 0
  · subst hy; simp [RightTwistOpt, opInvOpt, opMulOpt, opDivOpt]
  · simp [RightTwistOpt, opInvOpt, opMulOpt, opDivOpt, hy, div_eq_mul_inv]

/-- Refusal separation witness: RightTwist(inv, div) refuses y = 0 while mul accepts y = 0. -/
theorem rightTwist_divOpt_invOpt_ne_mulOpt :
    RightTwistOpt opInvOpt opDivOpt ≠ opMulOpt := by
  intro h
  have h0 : RightTwistOpt opInvOpt opDivOpt 1 0 = opMulOpt 1 0 := congrFun (congrFun h 1) 0
  simp [RightTwistOpt, opInvOpt, opDivOpt, opMulOpt] at h0

theorem postComp_half_add_eq_avg : PostComp opHalf opAdd = opAvg := rfl

theorem size4Twist_sub_half_eq_add : Size4Twist opHalf opSub = opAdd := by
  funext x y; simp [Size4Twist, opHalf, opSub, opAdd]

theorem size4Twist_mul_inv_eq_div (x y : ℚ) (hy : y ≠ 0) :
    Size4Twist opInv opMul x y = opDiv x y := by
  simp [Size4Twist, opInv, opMul, opDiv]
  field_simp [hy]

-- ============================================================================
-- 5. Level-3 Laws Discovered by Mechanical Composition Search (Polymorphic!)
-- ============================================================================

theorem l3_rightTwist_leftTwist_comm {α β γ : Type} (u : β → β) (v : α → α) (B : α → β → γ) :
    RightTwist u (LeftTwist v B) = LeftTwist v (RightTwist u B) := rfl

theorem l3_bothTwist_eq_right_left {α β : Type} (u : α → α) (B : α → α → β) :
    BothTwist u B = RightTwist u (LeftTwist u B) := rfl

theorem l3_binTrans_eq_post_both {α : Type} (u : α → α) (B : α → α → α) :
    BinTrans u B = PostComp u (BothTwist u B) := rfl

theorem l3_post_both_comm {α : Type} (u : α → α) (B : α → α → α) :
    PostComp u (BothTwist u B) = BothTwist u (PostComp u B) := rfl

theorem l3_swap_comm_postComp {α β γ : Type} (u : β → γ) (B : α → α → β) :
    Swap (PostComp u B) = PostComp u (Swap B) := rfl

theorem l3_swap_comm_bothTwist {α β : Type} (u : α → α) (B : α → α → β) :
    Swap (BothTwist u B) = BothTwist u (Swap B) := rfl

theorem l3_swap_comm_binTrans {α : Type} (u : α → α) (B : α → α → α) :
    Swap (BinTrans u B) = BinTrans u (Swap B) := rfl

theorem l3_swap_involution {α β : Type} (B : α → α → β) :
    Swap (Swap B) = B := rfl

theorem l3_diag_swap {α β : Type} (B : α → α → β) :
    Diag (Swap B) = Diag B := rfl

/-- Even-function absorption discovered in L3 search: RightTwist(minus) absorbed by RightTwist(sqr). -/
theorem l3_rightTwist_minus_absorb_sqr (B : ℚ → ℚ → ℚ) :
    RightTwist opMinus (RightTwist opSqr B) = RightTwist opSqr B := by
  funext x y; simp [RightTwist, opMinus, opSqr]

theorem l3_leftTwist_minus_absorb_sqr (B : ℚ → ℚ → ℚ) :
    LeftTwist opMinus (LeftTwist opSqr B) = LeftTwist opSqr B := by
  funext x y; simp [LeftTwist, opMinus, opSqr]

theorem l3_rightTwist_minus_involution (B : ℚ → ℚ → ℚ) :
    RightTwist opMinus (RightTwist opMinus B) = B := by
  funext x y; simp [RightTwist, opMinus]

/-- Refusal witness: RightTwistOpt(inv)^2 ≠ IdB because it refuses y = 0. -/
theorem l3_rightTwist_invOpt_sq_ne_id :
    RightTwistOpt opInvOpt (RightTwistOpt opInvOpt opAddOpt) ≠ opAddOpt := by
  intro h
  have h0 := congrFun (congrFun h 1) 0
  simp [RightTwistOpt, opInvOpt, opAddOpt] at h0

-- ============================================================================
-- 6. Honest Grammar-Bound Theorem (Why Fixed-Size Trees Have Bounded Leaf Count)
-- ============================================================================

inductive WiringTree : Type
  | leaf : WiringTree
  | un   : WiringTree → WiringTree
  | bin  : WiringTree → WiringTree → WiringTree

def WiringTree.size : WiringTree → ℕ
  | .leaf => 0
  | .un c => 1 + c.size
  | .bin l r => 1 + l.size + r.size

def WiringTree.leaves : WiringTree → ℕ
  | .leaf => 1
  | .un c => c.leaves
  | .bin l r => l.leaves + r.leaves

/-- Exact structural bound: any wiring tree with n operator nodes has at most n + 1 leaves. -/
theorem wiringTree_leaves_le_size_add_one (t : WiringTree) : t.leaves ≤ t.size + 1 := by
  induction t with
  | leaf => simp [WiringTree.leaves, WiringTree.size]
  | un c ih => simp [WiringTree.leaves, WiringTree.size]; omega
  | bin l r ihl ihr => simp [WiringTree.leaves, WiringTree.size]; omega

end WiringDiscoveries
