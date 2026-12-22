/-!
# SHADOWS-SPACE-001 (WP 6.41) — Edge-Smoothing Commutation Trichotomy (`dtbr_order_n_v14`)

Completes the exact algebraic trichotomy on `Δ³_ℚ` (together with WP 6.37):
  - Same edge `(0,1)` & `(0,1)`: Abelian for all `p, q > 0` (`WP 6.37`).
  - Disjoint edges `(0,1)` & `(2,3)`: Abelian **definitionally (`rfl`)** for all `p, q > 0`!
  - Overlapping edges `(0,1)` & `(1,2)`: **NON-abelian for ALL `p, q > 0`** at `e0`
    (`w2 = 0` vs `w2 = 1 / (p * q) ≠ 0`)!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV14

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def zero : Q := ⟨0, 1, by decide⟩
def one  : Q := ⟨1, 1, by decide⟩
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def divP (a : Q) (p : Nat) (hp : p > 0) : Q :=
  ⟨a.num, a.den * p, Nat.mul_pos a.den_pos hp⟩
def mulInt (a : Q) (k : Int) : Q :=
  ⟨a.num * k, a.den, a.den_pos⟩
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)
end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr, DecidableEq

def BaryEqv (a b : BaryState) : Prop :=
  Q.eqv a.w0 b.w0 ∧ Q.eqv a.w1 b.w1 ∧ Q.eqv a.w2 b.w2 ∧ Q.eqv a.w3 b.w3

def mixMid01 (p : Nat) (hp : p > 0) (s : BaryState) : BaryState :=
  let kp : Int := ((p - 1 : Nat) : Int)
  ⟨Q.divP (Q.add (Q.mulInt s.w0 kp) s.w1) p hp,
   Q.divP (Q.add s.w0 (Q.mulInt s.w1 kp)) p hp,
   s.w2, s.w3⟩

def mixMid12 (q : Nat) (hq : q > 0) (s : BaryState) : BaryState :=
  let kq : Int := ((q - 1 : Nat) : Int)
  ⟨s.w0,
   Q.divP (Q.add (Q.mulInt s.w1 kq) s.w2) q hq,
   Q.divP (Q.add s.w1 (Q.mulInt s.w2 kq)) q hq,
   s.w3⟩

def mixMid23 (q : Nat) (hq : q > 0) (s : BaryState) : BaryState :=
  let kq : Int := ((q - 1 : Nat) : Int)
  ⟨s.w0, s.w1,
   Q.divP (Q.add (Q.mulInt s.w2 kq) s.w3) q hq,
   Q.divP (Q.add s.w2 (Q.mulInt s.w3 kq)) q hq⟩

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩

/-- 1. Disjoint edges `(0,1)` and `(2,3)` commute **definitionally** for ALL `p, q > 0`! -/
theorem mixMid01_mixMid23_commutes_disjoint
    (p q : Nat) (hp : p > 0) (hq : q > 0) (s : BaryState) :
    mixMid01 p hp (mixMid23 q hq s) = mixMid23 q hq (mixMid01 p hp s) := rfl

/-- 2. Overlapping edges `(0,1)` and `(1,2)` are **NON-abelian for ALL `p, q > 0`** at `e0`!
    On `w2`, LHS is `0` while RHS is `1 / (p * q) ≠ 0`. -/
theorem mixMid01_mixMid12_do_not_commute_all_pq
    (p q : Nat) (hp : p > 0) (hq : q > 0) :
    ¬ BaryEqv (mixMid01 p hp (mixMid12 q hq e0)) (mixMid12 q hq (mixMid01 p hp e0)) := by
  intro h
  have hw2 := h.2.2.1
  simp [mixMid01, mixMid12, e0, Q.eqv, Q.add, Q.divP, Q.mulInt, Q.one, Q.zero] at hw2
  omega

end DTBROrderNV14
