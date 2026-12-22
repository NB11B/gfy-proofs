/-!
# SHADOWS-SPACE-001 (WP 6.60) — Quaternion Associativity, `Q_8` & Canonical Eisenstein `C_6` (`dtbr_order_n_v31`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. **Quaternion Associativity:** `quat_mul_assoc : qMul (qMul p q) r = qMul p (qMul q r)` for ALL `p, q, r : DTBR4`!
  2. **Exact 8-Element Quaternion Group `Q_8 = {±1, ±i, ±j, ±k}`:**
     - `q8_all_8_distinct`: all 8 elements pairwise distinct (`[]`, zero axioms)
     - `q8_fundamental_relations`: `i^2 = j^2 = k^2 = i*j*k = -1` (`[]`, zero axioms)
  3. **Canonical Eisenstein `C_6` (`mulUnit6 s = ⟨s.l0 - s.l1, s.l0, s.l2, s.l3⟩` in the `a^2 - ab + b^2` basis):**
     - `mulUnit6_canonical_order6`: `mulUnit6^6 s = s` universally!
     - `mulUnit6_canonical_6_distinct`: orbit of `(1, 0)` has 6 pairwise distinct units (`[]`, zero axioms)!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV31

structure DTBR4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
deriving Repr, DecidableEq

/-! ### 1. Hamilton Quaternions: Associativity & `Q_8` -/

def qMul (p q : DTBR4) : DTBR4 :=
  ⟨p.l0 * q.l0 - p.l1 * q.l1 - p.l2 * q.l2 - p.l3 * q.l3,
   p.l0 * q.l1 + p.l1 * q.l0 + p.l2 * q.l3 - p.l3 * q.l2,
   p.l0 * q.l2 - p.l1 * q.l3 + p.l2 * q.l0 + p.l3 * q.l1,
   p.l0 * q.l3 + p.l1 * q.l2 - p.l2 * q.l1 + p.l3 * q.l0⟩

/-- 1. Universal associativity of Hamilton quaternion multiplication over `DTBR4`. -/
theorem quat_mul_assoc (p q r : DTBR4) :
    qMul (qMul p q) r = qMul p (qMul q r) := by
  cases p with | mk a b c d =>
  cases q with | mk e f g h =>
  cases r with | mk u v w x =>
  simp only [qMul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  congr 1 <;> omega

def q1  : DTBR4 := ⟨1, 0, 0, 0⟩
def qn1 : DTBR4 := ⟨-1, 0, 0, 0⟩
def qi  : DTBR4 := ⟨0, 1, 0, 0⟩
def qni : DTBR4 := ⟨0, -1, 0, 0⟩
def qj  : DTBR4 := ⟨0, 0, 1, 0⟩
def qnj : DTBR4 := ⟨0, 0, -1, 0⟩
def qk  : DTBR4 := ⟨0, 0, 0, 1⟩
def qnk : DTBR4 := ⟨0, 0, 0, -1⟩

/-- 2a. All 8 elements of `Q_8` are pairwise distinct. -/
theorem q8_all_8_distinct : [q1, qn1, qi, qni, qj, qnj, qk, qnk].Nodup := by decide

/-- 2b. Fundamental Hamilton relations `i^2 = j^2 = k^2 = i*j*k = -1`. -/
theorem q8_fundamental_relations :
    qMul qi qi = qn1 ∧ qMul qj qj = qn1 ∧ qMul qk qk = qn1 ∧ qMul (qMul qi qj) qk = qn1 := by
  decide

/-! ### 2. Canonical Eisenstein `C_6` (`(a, b) ↦ (a - b, a)` in `a^2 - ab + b^2` Basis) -/

def mulUnit6 (s : DTBR4) : DTBR4 := ⟨s.l0 - s.l1, s.l0, s.l2, s.l3⟩

/-- 3a. Universal order-6 periodicity of the canonical `(a - b, a)` generator. -/
theorem mulUnit6_canonical_order6 (s : DTBR4) :
    mulUnit6 (mulUnit6 (mulUnit6 (mulUnit6 (mulUnit6 (mulUnit6 s))))) = s := by
  cases s with | mk a b l2 l3 =>
  simp only [mulUnit6]
  congr 1 <;> omega

/-- 3b. All 6 canonical hexagonal units in the orbit of `(1, 0)` are pairwise distinct. -/
theorem mulUnit6_canonical_6_distinct :
    let u0 : DTBR4 := ⟨1, 0, 0, 0⟩
    let u1 := mulUnit6 u0
    let u2 := mulUnit6 u1
    let u3 := mulUnit6 u2
    let u4 := mulUnit6 u3
    let u5 := mulUnit6 u4
    [u0, u1, u2, u3, u4, u5].Nodup := by
  decide

end DTBROrderNV31
