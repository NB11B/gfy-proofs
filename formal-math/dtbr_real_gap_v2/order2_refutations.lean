namespace DTBROrder2Falsify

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
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)
end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr

abbrev DTBROp := BaryState → BaryState

def StateEqv (a b : BaryState) : Prop :=
  Q.eqv a.w0 b.w0 ∧ Q.eqv a.w1 b.w1 ∧
  Q.eqv a.w2 b.w2 ∧ Q.eqv a.w3 b.w3

def Omega (s : BaryState) : Q :=
  Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)

def IsInversePair (g gInv : DTBROp) : Prop :=
  (∀ s : BaryState, StateEqv (gInv (g s)) s) ∧
  (∀ s : BaryState, StateEqv (g (gInv s)) s)

def OmegaConserved (f : DTBROp) : Prop :=
  ∀ s : BaryState, Q.eqv (Omega (f s)) (Omega s)

def e0 : BaryState := ⟨Q.one, Q.zero, Q.zero, Q.zero⟩
def e1 : BaryState := ⟨Q.zero, Q.one, Q.zero, Q.zero⟩

/-- Non-conserving operator: adds 1 unit to lane w0. -/
def leakyOp (s : BaryState) : BaryState :=
  { s with w0 := Q.add s.w0 Q.one }

/-- Non-invertible collapsing operator: discards state and returns e0. -/
def collapseOp (_s : BaryState) : BaryState := e0

theorem leakyOp_not_omega_conserved : ¬ OmegaConserved leakyOp := by
  intro h
  have h0 := h e0
  simp [Omega, leakyOp, e0, Q.add, Q.one, Q.zero, Q.eqv] at h0

theorem collapseOp_not_inverse_pair : ¬ IsInversePair collapseOp collapseOp := by
  intro h
  have h1 := (h.1 e1).1
  simp [collapseOp, e0, e1, Q.one, Q.zero, Q.eqv] at h1

end DTBROrder2Falsify
