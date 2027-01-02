import CoreAlgebra

/-!
# Exact Rational Numbers `Q` (Pure Lean 4 Core, Zero Mathlib, Zero Axioms)

Defines exact rational numbers `Q` as reduced fractions `(num : Int, den : Nat)` with
`den > 0` and `Nat.gcd num.natAbs den = 1`, and proves `CoreField Q`.
-/

namespace CoreConcrete

/-- Exact rational number in canonical lowest terms. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  coprime : Nat.gcd num.natAbs den = 1

namespace Q

theorem ext {a b : Q} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a; cases b
  simp only at hn hd
  subst hn; subst hd; rfl

instance : DecidableEq Q := fun a b =>
  if hn : a.num = b.num then
    if hd : a.den = b.den then
      isTrue (ext hn hd)
    else
      isFalse (fun h => hd (congrArg Q.den h))
  else
    isFalse (fun h => hn (congrArg Q.num h))

private theorem dvd_of_dvd_mul_left_of_gcd_one {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ Nat.gcd (a * c) (b * c) :=
    Nat.dvd_gcd (Nat.dvd_mul_right a c) hdvd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h1
  exact h1

private theorem natAbs_mul_nat (x : Int) (n : Nat) :
    (x * (n : Int)).natAbs = x.natAbs * n := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]

theorem eq_iff {a b : Q} : a = b ↔ a.num * (b.den : Int) = b.num * (a.den : Int) := by
  constructor
  · intro h; subst h; rfl
  · intro h
    have habs : a.num.natAbs * b.den = b.num.natAbs * a.den := by
      have h1 := congrArg Int.natAbs h
      rw [natAbs_mul_nat, natAbs_mul_nat] at h1
      exact h1
    have hdvd1 : a.den ∣ b.den := by
      have hcop : Nat.gcd a.den a.num.natAbs = 1 := by rw [Nat.gcd_comm]; exact a.coprime
      have hm : a.den ∣ a.num.natAbs * b.den := by
        rw [habs]; exact Nat.dvd_mul_left a.den b.num.natAbs
      exact dvd_of_dvd_mul_left_of_gcd_one hcop hm
    have hdvd2 : b.den ∣ a.den := by
      have hcop : Nat.gcd b.den b.num.natAbs = 1 := by rw [Nat.gcd_comm]; exact b.coprime
      have hm : b.den ∣ b.num.natAbs * a.den := by
        rw [← habs]; exact Nat.dvd_mul_left b.den a.num.natAbs
      exact dvd_of_dvd_mul_left_of_gcd_one hcop hm
    have hden : a.den = b.den := Nat.dvd_antisymm hdvd1 hdvd2
    have hden_ne : (a.den : Int) ≠ 0 := by
      have := a.den_pos; omega
    rw [hden] at h
    have hnum : a.num = b.num := Int.eq_of_mul_eq_mul_right (by rw [← hden]; exact hden_ne) h
    exact ext hnum hden

private theorem gcd_pos_of_pos_right (a : Nat) {b : Nat} (hb : 0 < b) : 0 < Nat.gcd a b := by
  have hne : Nat.gcd a b ≠ 0 := by
    intro h
    have := Nat.eq_zero_of_gcd_eq_zero_right h
    omega
  omega

private theorem div_gcd_pos_right (a : Nat) {b : Nat} (hb : 0 < b) :
    0 < b / Nat.gcd a b := by
  have hg : 0 < Nat.gcd a b := gcd_pos_of_pos_right a hb
  have hdvd : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hle : Nat.gcd a b ≤ b := Nat.le_of_dvd hb hdvd
  exact Nat.div_pos hle hg

private theorem gcd_div_gcd (a : Nat) {b : Nat} (hb : 0 < b) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  have hg : 0 < Nat.gcd a b := gcd_pos_of_pos_right a hb
  have h2 : Nat.gcd (a / Nat.gcd a b * Nat.gcd a b) (b / Nat.gcd a b * Nat.gcd a b) =
            Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) * Nat.gcd a b :=
    Nat.gcd_mul_right (a / Nat.gcd a b) (Nat.gcd a b) (b / Nat.gcd a b)
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
      Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] at h2
  have h3 : 1 * Nat.gcd a b = Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) * Nat.gcd a b := by
    rw [Nat.one_mul]; exact h2
  exact (Nat.eq_of_mul_eq_mul_right hg h3).symm

private theorem int_ediv_mul_of_natAbs_dvd (n : Int) (g : Nat) (hdvd : g ∣ n.natAbs) :
    (n / (g : Int)) * (g : Int) = n := by
  have hg_dvd : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr hdvd
  exact Int.ediv_mul_cancel hg_dvd

private theorem natAbs_ediv_of_dvd (n : Int) (g : Nat) (hg : 0 < g) (hdvd : g ∣ n.natAbs) :
    (n / (g : Int)).natAbs = n.natAbs / g := by
  have hm := int_ediv_mul_of_natAbs_dvd n g hdvd
  have h1 : (n / (g : Int)).natAbs * g = n.natAbs := by
    have := congrArg Int.natAbs hm
    rw [natAbs_mul_nat] at this
    exact this
  have h2 : (n / (g : Int)).natAbs * g = (n.natAbs / g) * g := by
    rw [h1, Nat.div_mul_cancel hdvd]
  exact Nat.eq_of_mul_eq_mul_right hg h2

/-- Construct a reduced rational from `(n : Int, d : Nat)` with `d > 0`. -/
def mk' (n : Int) (d : Nat) (hd : 0 < d) : Q where
  num := n / ((Nat.gcd n.natAbs d : Nat) : Int)
  den := d / Nat.gcd n.natAbs d
  den_pos := div_gcd_pos_right n.natAbs hd
  coprime := by
    have hg : 0 < Nat.gcd n.natAbs d := gcd_pos_of_pos_right n.natAbs hd
    rw [natAbs_ediv_of_dvd n (Nat.gcd n.natAbs d) hg (Nat.gcd_dvd_left n.natAbs d)]
    exact gcd_div_gcd n.natAbs hd

theorem mk'_num_den (n : Int) (d : Nat) (hd : 0 < d) :
    (mk' n d hd).num * (d : Int) = n * ((mk' n d hd).den : Int) := by
  unfold mk'
  dsimp only
  let g := Nat.gcd n.natAbs d
  have h1 : (n / (g : Int)) * (g : Int) = n :=
    int_ediv_mul_of_natAbs_dvd n g (Nat.gcd_dvd_left n.natAbs d)
  have h2 : (d / g) * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n.natAbs d)
  have h2' : ((d / g : Nat) : Int) * (g : Int) = (d : Int) := by
    rw [← Int.natCast_mul, h2]
  calc
    (n / (g : Int)) * (d : Int)
        = (n / (g : Int)) * (((d / g : Nat) : Int) * (g : Int)) := by rw [h2']
    _   = ((n / (g : Int)) * (g : Int)) * ((d / g : Nat) : Int) := by
            rw [Int.mul_comm ((d / g : Nat) : Int) (g : Int), ← Int.mul_assoc]
    _   = n * ((d / g : Nat) : Int) := by rw [h1]

def zero : Q := ⟨0, 1, by omega, by decide⟩
def one : Q := ⟨1, 1, by omega, by decide⟩

def ofInt (n : Int) : Q :=
  ⟨n, 1, by omega, by simp [Nat.gcd_one_right]⟩

def ofNat (n : Nat) : Q := ofInt (n : Int)

def add (a b : Q) : Q :=
  mk' (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def neg (a : Q) : Q where
  num := -a.num
  den := a.den
  den_pos := a.den_pos
  coprime := by rw [Int.natAbs_neg]; exact a.coprime

def mul (a b : Q) : Q :=
  mk' (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def inv (a : Q) : Q :=
  if h : a.num = 0 then zero
  else if hpos : 0 < a.num then
    mk' (a.den : Int) a.num.natAbs (by omega)
  else
    mk' (-(a.den : Int)) a.num.natAbs (by omega)

theorem num_eq_zero_iff {a : Q} : a.num = 0 ↔ a = zero := by
  constructor
  · intro h
    apply eq_iff.mpr
    simp [zero, h]
  · intro h
    subst h; rfl

private theorem int_mul_cancel_pos {x y : Int} {d : Nat} (hd : 0 < d)
    (h : x * (d : Int) = y * (d : Int)) : x = y :=
  Int.eq_of_mul_eq_mul_right (by omega) h

theorem add_num_den (a b : Q) :
    (add a b).num * ((a.den * b.den : Nat) : Int) =
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((add a b).den : Int) :=
  mk'_num_den _ _ _

theorem mul_num_den (a b : Q) :
    (mul a b).num * ((a.den * b.den : Nat) : Int) =
      (a.num * b.num) * ((mul a b).den : Int) :=
  mk'_num_den _ _ _

theorem add_comm (a b : Q) : add a b = add b a := by
  apply eq_iff.mpr
  have h1 := add_num_den a b
  have h2 := add_num_den b a
  have hden : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  apply int_mul_cancel_pos hden
  have hc : ((b.den * a.den : Nat) : Int) = ((a.den * b.den : Nat) : Int) := by
    rw [Nat.mul_comm]
  rw [hc] at h2
  calc
    (add a b).num * ((add b a).den : Int) * ((a.den * b.den : Nat) : Int)
        = ((add a b).num * ((a.den * b.den : Nat) : Int)) * ((add b a).den : Int) := by ac_rfl
    _   = (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((add a b).den : Int) * ((add b a).den : Int) := by
            rw [h1]
    _   = ((b.num * (a.den : Int) + a.num * (b.den : Int)) * ((add b a).den : Int)) * ((add a b).den : Int) := by
            rw [Int.add_comm (a.num * (b.den : Int))]; ac_rfl
    _   = ((add b a).num * ((a.den * b.den : Nat) : Int)) * ((add a b).den : Int) := by
            rw [← h2]
    _   = (add b a).num * ((add a b).den : Int) * ((a.den * b.den : Nat) : Int) := by ac_rfl

theorem add_assoc (a b c : Q) : add (add a b) c = add a (add b c) := by
  apply eq_iff.mpr
  have h1 := add_num_den a b
  have h2 := add_num_den (add a b) c
  have h3 := add_num_den b c
  have h4 := add_num_den a (add b c)
  have hd : 0 < a.den * b.den * c.den * (add a b).den * (add b c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
      (add a b).den_pos) (add b c).den_pos
  apply int_mul_cancel_pos hd
  have h1' : (add a b).num * (a.den : Int) * (b.den : Int) =
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((add a b).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using h1
  have h2' : (add (add a b) c).num * ((add a b).den : Int) * (c.den : Int) =
      ((add a b).num * (c.den : Int) + c.num * ((add a b).den : Int)) * ((add (add a b) c).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using h2
  have h3' : (add b c).num * (b.den : Int) * (c.den : Int) =
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((add b c).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using h3
  have h4' : (add a (add b c)).num * (a.den : Int) * ((add b c).den : Int) =
      (a.num * ((add b c).den : Int) + (add b c).num * (a.den : Int)) * ((add a (add b c)).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using h4
  let K := ((add (add a b) c).den : Int) * ((add a (add b c)).den : Int) *
           ((add a b).den : Int) * ((add b c).den : Int)
  have hL : (add (add a b) c).num * ((add a (add b c)).den : Int) *
      ((a.den * b.den * c.den * (add a b).den * (add b c).den : Nat) : Int) =
      (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
       c.num * (a.den : Int) * (b.den : Int)) * K := by
    have s1 : (add (add a b) c).num * ((add a (add b c)).den : Int) *
        ((a.den * b.den * c.den * (add a b).den * (add b c).den : Nat) : Int) =
        ((add (add a b) c).num * ((add a b).den : Int) * (c.den : Int)) *
        ((a.den : Int) * (b.den : Int) * ((add a (add b c)).den : Int) * ((add b c).den : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [s1, h2']
    have s2 : ((add a b).num * (c.den : Int) + c.num * ((add a b).den : Int)) *
        ((add (add a b) c).den : Int) *
        ((a.den : Int) * (b.den : Int) * ((add a (add b c)).den : Int) * ((add b c).den : Int)) =
        (((add a b).num * (a.den : Int) * (b.den : Int)) * (c.den : Int) +
         c.num * (a.den : Int) * (b.den : Int) * ((add a b).den : Int)) *
        (((add (add a b) c).den : Int) * ((add a (add b c)).den : Int) * ((add b c).den : Int)) := by
      simp only [Int.add_mul]; congr 1 <;> ac_rfl
    rw [s2, h1']
    simp only [K, Int.add_mul]
    congr 1
    · congr 1 <;> ac_rfl
    · ac_rfl
  have hR : (add a (add b c)).num * ((add (add a b) c).den : Int) *
      ((a.den * b.den * c.den * (add a b).den * (add b c).den : Nat) : Int) =
      (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
       c.num * (a.den : Int) * (b.den : Int)) * K := by
    have s1 : (add a (add b c)).num * ((add (add a b) c).den : Int) *
        ((a.den * b.den * c.den * (add a b).den * (add b c).den : Nat) : Int) =
        ((add a (add b c)).num * (a.den : Int) * ((add b c).den : Int)) *
        ((b.den : Int) * (c.den : Int) * ((add (add a b) c).den : Int) * ((add a b).den : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [s1, h4']
    have s2 : (a.num * ((add b c).den : Int) + (add b c).num * (a.den : Int)) *
        ((add a (add b c)).den : Int) *
        ((b.den : Int) * (c.den : Int) * ((add (add a b) c).den : Int) * ((add a b).den : Int)) =
        (a.num * (b.den : Int) * (c.den : Int) * ((add b c).den : Int) +
         ((add b c).num * (b.den : Int) * (c.den : Int)) * (a.den : Int)) *
        (((add (add a b) c).den : Int) * ((add a (add b c)).den : Int) * ((add a b).den : Int)) := by
      simp only [Int.add_mul]; congr 1 <;> ac_rfl
    rw [s2, h3']
    simp only [K, Int.add_mul, Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  rw [hL, hR]

theorem zero_add (a : Q) : add zero a = a := by
  apply eq_iff.mpr
  have h1 := add_num_den zero a
  have hz_num : zero.num = 0 := rfl
  have hz_den : zero.den = 1 := rfl
  rw [hz_num, hz_den] at h1
  simpa [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul] using h1

theorem add_zero (a : Q) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_left_neg (a : Q) : add (neg a) a = zero := by
  apply eq_iff.mpr
  have h1 := add_num_den (neg a) a
  have h0 : (neg a).num * (a.den : Int) + a.num * ((neg a).den : Int) = 0 := by
    simp only [neg, Int.neg_mul, Int.add_left_neg]
  rw [h0, Int.zero_mul] at h1
  have hnum : (add (neg a) a).num = 0 := by
    rcases Int.mul_eq_zero.mp h1 with h | h
    · exact h
    · exfalso
      have hpos : 0 < a.den * a.den := Nat.mul_pos a.den_pos a.den_pos
      have hne : ((a.den * a.den : Nat) : Int) ≠ 0 := by omega
      exact hne h
  simp [zero, hnum]

theorem mul_comm (a b : Q) : mul a b = mul b a := by
  apply eq_iff.mpr
  have h1 := mul_num_den a b
  have h2 := mul_num_den b a
  have hden : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  apply int_mul_cancel_pos hden
  have hc : ((b.den * a.den : Nat) : Int) = ((a.den * b.den : Nat) : Int) := by
    rw [Nat.mul_comm]
  rw [hc] at h2
  calc
    (mul a b).num * ((mul b a).den : Int) * ((a.den * b.den : Nat) : Int)
        = ((mul a b).num * ((a.den * b.den : Nat) : Int)) * ((mul b a).den : Int) := by ac_rfl
    _   = (a.num * b.num) * ((mul a b).den : Int) * ((mul b a).den : Int) := by rw [h1]
    _   = ((b.num * a.num) * ((mul b a).den : Int)) * ((mul a b).den : Int) := by ac_rfl
    _   = ((mul b a).num * ((a.den * b.den : Nat) : Int)) * ((mul a b).den : Int) := by rw [← h2]
    _   = (mul b a).num * ((mul a b).den : Int) * ((a.den * b.den : Nat) : Int) := by ac_rfl

theorem mul_assoc (a b c : Q) : mul (mul a b) c = mul a (mul b c) := by
  apply eq_iff.mpr
  have h1 := mul_num_den a b
  have h2 := mul_num_den (mul a b) c
  have h3 := mul_num_den b c
  have h4 := mul_num_den a (mul b c)
  have hd : 0 < a.den * b.den * c.den * (mul a b).den * (mul b c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
      (mul a b).den_pos) (mul b c).den_pos
  apply int_mul_cancel_pos hd
  have h1' : (mul a b).num * (a.den : Int) * (b.den : Int) = a.num * b.num * ((mul a b).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using h1
  have h2' : (mul (mul a b) c).num * ((mul a b).den : Int) * (c.den : Int) =
      (mul a b).num * c.num * ((mul (mul a b) c).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using h2
  have h3' : (mul b c).num * (b.den : Int) * (c.den : Int) = b.num * c.num * ((mul b c).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using h3
  have h4' : (mul a (mul b c)).num * (a.den : Int) * ((mul b c).den : Int) =
      a.num * (mul b c).num * ((mul a (mul b c)).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using h4
  have hL : (mul (mul a b) c).num * ((mul a (mul b c)).den : Int) *
      ((a.den * b.den * c.den * (mul a b).den * (mul b c).den : Nat) : Int) =
      a.num * b.num * c.num * ((mul (mul a b) c).den : Int) * ((mul a (mul b c)).den : Int) *
      ((mul a b).den : Int) * ((mul b c).den : Int) := by
    have s1 : (mul (mul a b) c).num * ((mul a (mul b c)).den : Int) *
        ((a.den * b.den * c.den * (mul a b).den * (mul b c).den : Nat) : Int) =
        ((mul (mul a b) c).num * ((mul a b).den : Int) * (c.den : Int)) *
        ((a.den : Int) * (b.den : Int) * ((mul a (mul b c)).den : Int) * ((mul b c).den : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [s1, h2']
    have s2 : (mul a b).num * c.num * ((mul (mul a b) c).den : Int) *
        ((a.den : Int) * (b.den : Int) * ((mul a (mul b c)).den : Int) * ((mul b c).den : Int)) =
        ((mul a b).num * (a.den : Int) * (b.den : Int)) *
        (c.num * ((mul (mul a b) c).den : Int) * ((mul a (mul b c)).den : Int) * ((mul b c).den : Int)) := by
      ac_rfl
    rw [s2, h1']; ac_rfl
  have hR : (mul a (mul b c)).num * ((mul (mul a b) c).den : Int) *
      ((a.den * b.den * c.den * (mul a b).den * (mul b c).den : Nat) : Int) =
      a.num * b.num * c.num * ((mul (mul a b) c).den : Int) * ((mul a (mul b c)).den : Int) *
      ((mul a b).den : Int) * ((mul b c).den : Int) := by
    have s1 : (mul a (mul b c)).num * ((mul (mul a b) c).den : Int) *
        ((a.den * b.den * c.den * (mul a b).den * (mul b c).den : Nat) : Int) =
        ((mul a (mul b c)).num * (a.den : Int) * ((mul b c).den : Int)) *
        ((b.den : Int) * (c.den : Int) * ((mul (mul a b) c).den : Int) * ((mul a b).den : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [s1, h4']
    have s2 : a.num * (mul b c).num * ((mul a (mul b c)).den : Int) *
        ((b.den : Int) * (c.den : Int) * ((mul (mul a b) c).den : Int) * ((mul a b).den : Int)) =
        ((mul b c).num * (b.den : Int) * (c.den : Int)) *
        (a.num * ((mul a (mul b c)).den : Int) * ((mul (mul a b) c).den : Int) * ((mul a b).den : Int)) := by
      ac_rfl
    rw [s2, h3']; ac_rfl
  rw [hL, hR]

theorem one_mul (a : Q) : mul one a = a := by
  apply eq_iff.mpr
  have h1 := mul_num_den one a
  simp only [one, Int.one_mul, Nat.one_mul] at h1
  exact h1

theorem mul_one (a : Q) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem left_distrib (a b c : Q) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply eq_iff.mpr
  have hbc := add_num_den b c
  have hL1 := mul_num_den a (add b c)
  have hab := mul_num_den a b
  have hac := mul_num_den a c
  have hR1 := add_num_den (mul a b) (mul a c)
  have hd : 0 < a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos a.den_pos a.den_pos) b.den_pos) c.den_pos)
      (add b c).den_pos) (mul a b).den_pos) (mul a c).den_pos
  apply int_mul_cancel_pos hd
  have hbc' : (add b c).num * (b.den : Int) * (c.den : Int) =
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((add b c).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using hbc
  have hL1' : (mul a (add b c)).num * (a.den : Int) * ((add b c).den : Int) =
      a.num * (add b c).num * ((mul a (add b c)).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using hL1
  have hab' : (mul a b).num * (a.den : Int) * (b.den : Int) = a.num * b.num * ((mul a b).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using hab
  have hac' : (mul a c).num * (a.den : Int) * (c.den : Int) = a.num * c.num * ((mul a c).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using hac
  have hR1' : (add (mul a b) (mul a c)).num * ((mul a b).den : Int) * ((mul a c).den : Int) =
      ((mul a b).num * ((mul a c).den : Int) + (mul a c).num * ((mul a b).den : Int)) *
      ((add (mul a b) (mul a c)).den : Int) := by
    simpa [Int.natCast_mul, Int.mul_assoc] using hR1
  let K := (a.den : Int) * ((mul a (add b c)).den : Int) * ((add (mul a b) (mul a c)).den : Int) *
           ((add b c).den : Int) * ((mul a b).den : Int) * ((mul a c).den : Int)
  have hLHS : (mul a (add b c)).num * ((add (mul a b) (mul a c)).den : Int) *
      ((a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den : Nat) : Int) =
      (a.num * b.num * (c.den : Int) + a.num * c.num * (b.den : Int)) * K := by
    have s1 : (mul a (add b c)).num * ((add (mul a b) (mul a c)).den : Int) *
        ((a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den : Nat) : Int) =
        ((mul a (add b c)).num * (a.den : Int) * ((add b c).den : Int)) *
        ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((add (mul a b) (mul a c)).den : Int) *
         ((mul a b).den : Int) * ((mul a c).den : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [s1, hL1']
    have s2 : a.num * (add b c).num * ((mul a (add b c)).den : Int) *
        ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((add (mul a b) (mul a c)).den : Int) *
         ((mul a b).den : Int) * ((mul a c).den : Int)) =
        ((add b c).num * (b.den : Int) * (c.den : Int)) *
        (a.num * (a.den : Int) * ((mul a (add b c)).den : Int) * ((add (mul a b) (mul a c)).den : Int) *
         ((mul a b).den : Int) * ((mul a c).den : Int)) := by
      ac_rfl
    rw [s2, hbc']
    simp only [K, Int.add_mul]
    congr 1 <;> ac_rfl
  have hRHS : (add (mul a b) (mul a c)).num * ((mul a (add b c)).den : Int) *
      ((a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den : Nat) : Int) =
      (a.num * b.num * (c.den : Int) + a.num * c.num * (b.den : Int)) * K := by
    have s1 : (add (mul a b) (mul a c)).num * ((mul a (add b c)).den : Int) *
        ((a.den * a.den * b.den * c.den * (add b c).den * (mul a b).den * (mul a c).den : Nat) : Int) =
        ((add (mul a b) (mul a c)).num * ((mul a b).den : Int) * ((mul a c).den : Int)) *
        ((a.den : Int) * (a.den : Int) * (b.den : Int) * (c.den : Int) * ((mul a (add b c)).den : Int) *
         ((add b c).den : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [s1, hR1']
    have s2 : ((mul a b).num * ((mul a c).den : Int) + (mul a c).num * ((mul a b).den : Int)) *
        ((add (mul a b) (mul a c)).den : Int) *
        ((a.den : Int) * (a.den : Int) * (b.den : Int) * (c.den : Int) * ((mul a (add b c)).den : Int) *
         ((add b c).den : Int)) =
        (((mul a b).num * (a.den : Int) * (b.den : Int)) * ((mul a c).den : Int) * (c.den : Int) +
         ((mul a c).num * (a.den : Int) * (c.den : Int)) * ((mul a b).den : Int) * (b.den : Int)) *
        ((a.den : Int) * ((mul a (add b c)).den : Int) * ((add (mul a b) (mul a c)).den : Int) *
         ((add b c).den : Int)) := by
      simp only [Int.add_mul]; congr 1 <;> ac_rfl
    rw [s2, hab', hac']
    simp only [K, Int.add_mul]
    congr 1 <;> ac_rfl
  rw [hLHS, hRHS]

theorem right_distrib (a b c : Q) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ zero) : mul a (inv a) = one := by
  have hnum : a.num ≠ 0 := fun h => ha (num_eq_zero_iff.mp h)
  apply eq_iff.mpr
  have hm := mul_num_den a (inv a)
  unfold inv at hm ⊢
  rw [dite_eq_right hnum] at hm ⊢
  refine Decidable.byCases (p := 0 < a.num) (fun hpos => ?_) (fun hpos => ?_)
  · rw [dite_eq_left hpos] at hm ⊢
    let b := mk' (a.den : Int) a.num.natAbs (by omega)
    have hinv : b.num * (a.num.natAbs : Int) = (a.den : Int) * (b.den : Int) :=
      mk'_num_den (a.den : Int) a.num.natAbs (by omega)
    have hcast : (a.num.natAbs : Int) = a.num := by omega
    rw [hcast] at hinv
    have hden : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
    apply int_mul_cancel_pos hden
    simp only [one, Int.one_mul]
    rw [Int.mul_comm a.num b.num, hinv] at hm
    rw [Int.natCast_mul] at hm ⊢
    simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hm
  · rw [dite_eq_right hpos] at hm ⊢
    let b := mk' (-(a.den : Int)) a.num.natAbs (by omega)
    have hinv : b.num * (a.num.natAbs : Int) = (-(a.den : Int)) * (b.den : Int) :=
      mk'_num_den (-(a.den : Int)) a.num.natAbs (by omega)
    have hcast : (a.num.natAbs : Int) = -a.num := by omega
    rw [hcast] at hinv
    have hinv2 : b.num * a.num = (a.den : Int) * (b.den : Int) := by
      rw [Int.mul_neg, Int.neg_mul] at hinv
      exact Int.neg_inj.mp hinv
    have hden : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
    apply int_mul_cancel_pos hden
    simp only [one, Int.one_mul]
    rw [Int.mul_comm a.num b.num, hinv2] at hm
    rw [Int.natCast_mul] at hm ⊢
    simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hm

theorem inv_mul_cancel {a : Q} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem inv_zero : inv zero = zero := by
  unfold inv; simp [zero]

theorem zero_ne_one : zero ≠ one := by
  intro h
  have := congrArg Q.num h
  simp [zero, one] at this

instance : CoreField Q where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_left_neg := add_left_neg
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := left_distrib
  right_distrib := right_distrib
  mul_comm := mul_comm
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  inv_mul_cancel := inv_mul_cancel
  decEq := inferInstance

/-- Exact fraction constructor `frac n d` for `d > 0`. -/
def frac (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := mk' n d hd

end Q

end CoreConcrete
