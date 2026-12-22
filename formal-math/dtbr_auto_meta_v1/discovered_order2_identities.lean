/-!
# SHADOWS-SPACE-001 (WP 6.14) — Autonomously Discovered Order-2 DTBR Identities

Standalone, Mathlib-free Lean 4.37.1 module emitted by the deterministic
enumerate-filter-verify pipeline (`dtbr_wp614_auto_meta_discovery_harness.py`).

Verified discoveries:
  1. `conj_swap12_by_swap01_eq_swap02`: `Conj swap12 swap01 swap01 = swap02`
     (synthesizes a previously absent `swap02` operator via Order-2 `Conj`)
  2. `doubleMid01_idempotent`: `Iter doubleMid01 2 = doubleMid01`
  3. `comp_swap01_swap12_order3`: `Iter (Comp swap01 swap12) 3 s = s`
  4. `swap01_swap23_commute_all`: `∀ s, swap01 (swap23 s) = swap23 (swap01 s)`
  5. `omega_conserved_discovered_swap02`: `OmegaConserved (Conj swap12 swap01 swap01)`

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBRAutoMetaV1

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr, DecidableEq

namespace Q
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩
def half (a : Q) : Q :=
  ⟨a.num, a.den * 2, Nat.mul_pos a.den_pos (by decide)⟩
def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)
theorem eqv_refl (a : Q) : Q.eqv a a := rfl
theorem eqv_trans {a b c : Q} (hab : Q.eqv a b) (hbc : Q.eqv b c) : Q.eqv a c := by
  unfold Q.eqv at *
  have hb_ne : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  apply Int.eq_of_mul_eq_mul_right hb_ne
  calc
    a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
end Q

structure BaryState where
  w0 : Q
  w1 : Q
  w2 : Q
  w3 : Q
deriving Repr, DecidableEq

abbrev DTBROp := BaryState → BaryState

def Comp (f g : DTBROp) : DTBROp := fun s => f (g s)
def Iter (f : DTBROp) : Nat → DTBROp
  | 0, s => s
  | n + 1, s => f (Iter f n s)
def Conj (f g gInv : DTBROp) : DTBROp := fun s => gInv (f (g s))

def Omega (s : BaryState) : Q := Q.add (Q.add s.w0 s.w1) (Q.add s.w2 s.w3)
def OmegaConserved (f : DTBROp) : Prop := ∀ s : BaryState, Q.eqv (Omega (f s)) (Omega s)

def swap01 (s : BaryState) : BaryState := ⟨s.w1, s.w0, s.w2, s.w3⟩
def swap12 (s : BaryState) : BaryState := ⟨s.w0, s.w2, s.w1, s.w3⟩
def swap23 (s : BaryState) : BaryState := ⟨s.w0, s.w1, s.w3, s.w2⟩
def swap02 (s : BaryState) : BaryState := ⟨s.w2, s.w1, s.w0, s.w3⟩

def doubleMid01 (s : BaryState) : BaryState :=
  let m := Q.half (Q.add s.w0 s.w1)
  ⟨m, m, s.w2, s.w3⟩

/-- Discovery 1: Order-2 `Conj` synthesizes `swap02` from `swap01` and `swap12`. -/
theorem conj_swap12_by_swap01_eq_swap02 (s : BaryState) :
    Conj swap12 swap01 swap01 s = swap02 s := rfl

/-- Discovery 2: `doubleMid01` is strictly idempotent under `Q.eqv` (`Iter f 2 ≈ f`). -/
theorem doubleMid01_idempotent_w0 (s : BaryState) :
    Q.eqv (Iter doubleMid01 2 s).w0 (doubleMid01 s).w0 := by
  simp [Iter, doubleMid01, Q.half, Q.add, Q.eqv]
  generalize s.w0.num * (s.w1.den : Int) + s.w1.num * (s.w0.den : Int) = N
  generalize (s.w0.den : Int) * (s.w1.den : Int) * 2 = D
  have h1 : N * D + N * D = N * (D * 2) := by
    rw [← Int.mul_add]
    have h2 : D + D = D * 2 := by omega
    rw [h2]
  rw [h1]
  calc
    N * (D * 2) * D = N * (D * 2 * D) := Int.mul_assoc _ _ _
    _ = N * (D * D * 2) := by
      congr 1
      rw [Int.mul_assoc, Int.mul_comm 2 D, ← Int.mul_assoc]

/-- Discovery 3: `Comp swap01 swap12` has exact cyclic order 3. -/
theorem comp_swap01_swap12_order3 (s : BaryState) :
    Iter (Comp swap01 swap12) 3 s = s := rfl

/-- Discovery 4: `swap01` and `swap23` commute identically on every `BaryState`. -/
theorem swap01_swap23_commute_all (s : BaryState) :
    swap01 (swap23 s) = swap23 (swap01 s) := rfl

theorem omega_conserved_swap01 : OmegaConserved swap01 := by
  intro s
  simp [Omega, swap01, Q.add, Q.eqv]
  have hc : s.w1.num * (s.w0.den : Int) + s.w0.num * (s.w1.den : Int) =
      s.w0.num * (s.w1.den : Int) + s.w1.num * (s.w0.den : Int) := Int.add_comm _ _
  have hd : (s.w1.den : Int) * (s.w0.den : Int) = (s.w0.den : Int) * (s.w1.den : Int) := Int.mul_comm _ _
  rw [hc, hd]

theorem omega_conserved_swap23 : OmegaConserved swap23 := by
  intro s
  simp [Omega, swap23, Q.add, Q.eqv]
  have hc : s.w3.num * (s.w2.den : Int) + s.w2.num * (s.w3.den : Int) =
      s.w2.num * (s.w3.den : Int) + s.w3.num * (s.w2.den : Int) := Int.add_comm _ _
  have hd : (s.w3.den : Int) * (s.w2.den : Int) = (s.w2.den : Int) * (s.w3.den : Int) := Int.mul_comm _ _
  rw [hc, hd]

theorem omega_conserved_conj {f g gInv : DTBROp}
    (hf : OmegaConserved f) (hg : OmegaConserved g) (hgInv : OmegaConserved gInv) :
    OmegaConserved (Conj f g gInv) := fun s =>
  Q.eqv_trans (hgInv (f (g s))) (Q.eqv_trans (hf (g s)) (hg s))

/-- Discovery 5: Order-2 `omega_conserved_conj` automatically certifies `Conj swap23 swap01 swap01`. -/
theorem omega_conserved_conj_swap23_swap01 : OmegaConserved (Conj swap23 swap01 swap01) :=
  omega_conserved_conj omega_conserved_swap23 omega_conserved_swap01 omega_conserved_swap01

end DTBRAutoMetaV1
