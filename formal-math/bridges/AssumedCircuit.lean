import ForMathlib.Circuit.Local
import FanForestKnowsAt

/-!
# Wire words and gln's circuits

Paper: §05, §08 (Theorem 3), §A.5, §C.
gln, imported: Circuit.Computes, HasCircuitOfLevel (ForMathlib/Circuit/Basic.lean),
HasCode (Code.lean), ShortList (Defs.lean), IsLocal (Local.lean).

Modeling choices: the two-bit code of a letter, the parse trees, the abstract lowering
and the ring of hold bits used for IsLocal are ours. Arities of the
escaped tags follow the catalog in §C.
-/

namespace AssumedCircuit

open ReadoutHistoryBridge (Op)
open Circuit (Computes HasCode code BitIndex ShortList HasCircuitOfLevel IsLocal Node)

/-! ## 1. The wire grammar of §08 -/

abbrev W := List Op

/-- A block body: D and T only. -/
def body : List Bool → W := List.map fun b => if b then .T else .D

/-- n(w) = 1 + #D + 2 #T. -/
def blockVal (b : List Bool) : ℕ := 1 + (b.map fun t => if t then 2 else 1).sum

/-- Registered tags. -/
inductive Tag where
  | legacy (o : Op)
  | esc (b4 b3 b2 b1 b0 : Bool)
  deriving DecidableEq, Repr

def bit (b : Bool) : Op := if b then .T else .D

def Tag.word : Tag → W
  | .legacy o => [.B, o]
  | .esc a b c d e => [.R, bit a, bit b, bit c, bit d, bit e]

/-- Arities from §C: RDD… nullary, RTTT… binary, the rest unary. -/
def Tag.arity : Tag → ℕ
  | .legacy _ => 2
  | .esc false false _ _ _ => 0
  | .esc true true true _ _ => 2
  | .esc _ _ _ _ _ => 1

mutual
inductive Operand where
  | lit (b : List Bool)
  | frac (n d : List Bool)
  | sub (e : Expr)
inductive Expr where
  | app (g : Tag) (args : List Operand)
end

def encBlock (b : List Bool) : W := body b ++ [.B]

mutual
def encO : Operand → W
  | .lit b => encBlock b
  | .frac n d => .R :: (encBlock n ++ encBlock d)
  | .sub e => .R :: .R :: encE e
def encE : Expr → W
  | .app g args => g.word ++ encL args
def encL : List Operand → W
  | [] => []
  | o :: os => encO o ++ encL os
end

mutual
def ValidO : Operand → Prop
  | .lit _ => True
  | .frac _ _ => True
  | .sub e => ValidE e
def ValidE : Expr → Prop
  | .app g args => args.length = g.arity ∧ ValidL args
def ValidL : List Operand → Prop
  | [] => True
  | o :: os => ValidO o ∧ ValidL os
end

/-- Prefix codes: an encoding followed by anything determines both parts. -/
def PrefixFree {A : Type} (V : A → Prop) (enc : A → W) : Prop :=
  ∀ a a' r r', V a → V a' → enc a ++ r = enc a' ++ r' → a = a' ∧ r = r'

theorem block_prefix : PrefixFree (fun _ => True) encBlock := by
  intro a
  induction a with
  | nil =>
    rintro (_ | ⟨_ | _, _⟩) r r' - - h <;> simp_all [encBlock, body]
  | cons t a ih =>
    rintro (_ | ⟨t', a'⟩) r r' - - h
    · cases t <;> simp [encBlock, body] at h
    · simp only [encBlock, body, List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have : t = t' := by cases t <;> cases t' <;> simp_all
      subst this
      obtain ⟨rfl, rfl⟩ := ih a' r r' trivial trivial (by simpa [encBlock, body] using h2)
      exact ⟨rfl, rfl⟩

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

theorem tag_prefix : PrefixFree (fun _ => True) Tag.word := by
  rintro (o | ⟨a, b, c, d, e⟩) (o' | ⟨a', b', c', d', e'⟩) r r' - - h <;>
    simp only [Tag.word, List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq,
      false_and] at h
  · obtain ⟨-, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨-, h1, h2, h3, h4, h5, rfl⟩ := h
    rw [bit_inj h1, bit_inj h2, bit_inj h3, bit_inj h4, bit_inj h5]; exact ⟨rfl, rfl⟩

theorem block_head (b : List Bool) (r : W) : ∃ o t, encBlock b ++ r = o :: t ∧ o ≠ .R := by
  rcases b with _ | ⟨_ | _, _⟩ <;> simp [encBlock, body]

mutual
theorem O_prefix : ∀ (a a' : Operand) (r r' : W), ValidO a → ValidO a' →
    encO a ++ r = encO a' ++ r' → a = a' ∧ r = r'
  | .lit b, a', r, r', _, _, h => by
    obtain ⟨o, t, e, ho⟩ := block_head b r
    cases a' with
    | lit b' =>
      obtain ⟨rfl, rfl⟩ := block_prefix b b' r r' trivial trivial h
      exact ⟨rfl, rfl⟩
    | frac _ _ => rw [encO, e] at h; simp [encO] at h; exact absurd h.1 ho
    | sub _ => rw [encO, e] at h; simp [encO] at h; exact absurd h.1 ho
  | .frac n d, a', r, r', _, _, h => by
    cases a' with
    | lit b' =>
      obtain ⟨o, t, e, ho⟩ := block_head b' r'
      rw [show encO (.lit b') = encBlock b' from rfl, e] at h
      simp [encO] at h; exact absurd h.1.symm ho
    | frac n' d' =>
      simp only [encO, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := block_prefix n n' _ _ trivial trivial h
      have h := List.append_cancel_left h
      obtain ⟨rfl, rfl⟩ := block_prefix d d' r r' trivial trivial h
      exact ⟨rfl, rfl⟩
    | sub _ =>
      obtain ⟨o, t, e, ho⟩ := block_head n (encBlock d ++ r)
      simp only [encO, List.cons_append, List.append_assoc, e, List.cons.injEq, true_and] at h
      exact absurd h.1 ho
  | .sub e, a', r, r', hv, hv', h => by
    cases a' with
    | lit b' =>
      obtain ⟨o, t, e', ho⟩ := block_head b' r'
      rw [show encO (.lit b') = encBlock b' from rfl, e'] at h
      simp [encO] at h; exact absurd h.1.symm ho
    | frac n' d' =>
      obtain ⟨o, t, e', ho⟩ := block_head n' (encBlock d' ++ r')
      simp only [encO, List.cons_append, List.append_assoc, e', List.cons.injEq, true_and] at h
      exact absurd h.1.symm ho
    | sub e' =>
      simp only [encO, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := E_prefix e e' r r' hv hv' h
      exact ⟨rfl, rfl⟩
theorem E_prefix : ∀ (a a' : Expr) (r r' : W), ValidE a → ValidE a' →
    encE a ++ r = encE a' ++ r' → a = a' ∧ r = r'
  | .app g args, .app g' args', r, r', hv, hv', h => by
    simp only [encE, List.append_assoc] at h
    obtain ⟨rfl, h⟩ := tag_prefix g g' _ _ trivial trivial h
    have h := List.append_cancel_left h
    obtain ⟨rfl, rfl⟩ := L_prefix args args' r r' (hv.1.trans hv'.1.symm) hv.2 hv'.2 h
    exact ⟨rfl, rfl⟩
theorem L_prefix : ∀ (a a' : List Operand) (r r' : W), a.length = a'.length → ValidL a → ValidL a' →
    encL a ++ r = encL a' ++ r' → a = a' ∧ r = r'
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | o :: os, o' :: os', r, r', hl, hv, hv', h => by
    simp only [encL, List.append_assoc] at h
    obtain ⟨rfl, h⟩ := O_prefix o o' _ _ hv.1 hv'.1 h
    have h := List.append_cancel_left h
    obtain ⟨rfl, rfl⟩ := L_prefix os os' r r' (by simpa using hl) hv.2 hv'.2 h
    exact ⟨rfl, rfl⟩
end

/-- A parse of w at a start sort is a valid tree whose serialization is w. -/
def Parses {A : Type} (V : A → Prop) (enc : A → W) (w : W) (a : A) : Prop := V a ∧ enc a = w

/-- Theorem 3, operand sort. -/
theorem unique_parse_O {w : W} {a a' : Operand} (h : Parses ValidO encO w a)
    (h' : Parses ValidO encO w a') : a = a' :=
  (O_prefix a a' [] [] h.1 h'.1 (by rw [h.2, h'.2])).1

/-- Theorem 3, expression sort. -/
theorem unique_parse_E {w : W} {a a' : Expr} (h : Parses ValidE encE w a)
    (h' : Parses ValidE encE w a') : a = a' :=
  (E_prefix a a' [] [] h.1 h'.1 (by rw [h.2, h'.2])).1

/-- The frozen word of §08. -/
def frozen : Expr :=
  .app (.legacy .B) [.sub (.app (.legacy .D) [.frac [] [true], .frac [] [false]]), .lit [false]]

theorem frozen_word : ValidE frozen ∧ encE frozen =
    [.B, .B, .R, .R, .B, .D, .R, .B, .T, .B, .R, .B, .D, .B, .D, .B] :=
  ⟨by simp [frozen, ValidE, ValidL, ValidO, Tag.arity], rfl⟩

/-- §A.5: RTTTTDBDB is admitted in both sorts. -/
theorem two_sorts :
    Parses ValidE encE [.R, .T, .T, .T, .T, .D, .B, .D, .B]
      (.app (.esc true true true true false) [.lit [], .lit [false]]) ∧
    Parses ValidO encO [.R, .T, .T, .T, .T, .D, .B, .D, .B] (.frac [true, true, true, true, false] [false]) ∧
    blockVal [true, true, true, true, false] = 10 ∧ blockVal [false] = 2 :=
  ⟨⟨by simp [ValidE, ValidL, ValidO, Tag.arity], rfl⟩, ⟨trivial, rfl⟩, rfl, rfl⟩

/-! ## 2. Compositional lowering -/

/-- An interpretation of the tags. -/
structure Interp (V : Type) where
  lit : ℕ → V
  frac : ℕ → ℕ → V
  app : Tag → List V → V

mutual
/-- Compositional lowering: each node is lowered from its lowered children, in order. -/
def lowerO {V : Type} (I : Interp V) : Operand → V
  | .lit b => I.lit (blockVal b)
  | .frac n d => I.frac (blockVal n) (blockVal d)
  | .sub e => lowerE I e
def lowerE {V : Type} (I : Interp V) : Expr → V
  | .app g args => I.app g (lowerL I args)
def lowerL {V : Type} (I : Interp V) : List Operand → List V
  | [] => []
  | o :: os => lowerO I o :: lowerL I os
end

/-- A map commuting with every recipe commutes with lowering. -/
structure Hom {V U : Type} (I : Interp V) (J : Interp U) (φ : V → U) : Prop where
  lit : ∀ n, φ (I.lit n) = J.lit n
  frac : ∀ n d, φ (I.frac n d) = J.frac n d
  app : ∀ g xs, φ (I.app g xs) = J.app g (xs.map φ)

mutual
theorem lowerO_hom {V U : Type} {I : Interp V} {J : Interp U} {φ : V → U} (H : Hom I J φ) :
    ∀ o, φ (lowerO I o) = lowerO J o
  | .lit _ => H.lit _
  | .frac _ _ => H.frac _ _
  | .sub e => lowerE_hom H e
theorem lowerE_hom {V U : Type} {I : Interp V} {J : Interp U} {φ : V → U} (H : Hom I J φ) :
    ∀ e, φ (lowerE I e) = lowerE J e
  | .app g args => by rw [lowerE, lowerE, H.app, lowerL_hom H args]
theorem lowerL_hom {V U : Type} {I : Interp V} {J : Interp U} {φ : V → U} (H : Hom I J φ) :
    ∀ os, (lowerL I os).map φ = lowerL J os
  | [] => rfl
  | o :: os => by rw [lowerL, lowerL, List.map_cons, lowerO_hom H o, lowerL_hom H os]
end

/-- Rational meaning of the four legacy tags. -/
def legacyVal : Tag → List ℚ → ℚ
  | .legacy .D, [a, b] => a + b
  | .legacy .T, [a, b] => a - b
  | .legacy .B, [a, b] => a * b
  | .legacy .R, [a, b] => a / b
  | _, _ => 0

def ratInterp : Interp ℚ := ⟨fun n => n, fun n d => (n : ℚ) / d, legacyVal⟩

theorem frozen_value : lowerE ratInterp frozen = 5 / 3 := by
  simp [frozen, lowerE, lowerL, lowerO, ratInterp, legacyVal, blockVal]; norm_num

/-! ## 3. Codes and circuits -/

def opBits : Op → Bool × Bool
  | .D => (false, false)
  | .T => (false, true)
  | .B => (true, false)
  | .R => (true, true)

def bitsOp : Bool × Bool → Op
  | (false, false) => .D
  | (false, true) => .T
  | (true, false) => .B
  | (true, true) => .R

theorem bitsOp_opBits (o : Op) : bitsOp (opBits o) = o := by cases o <;> rfl
theorem opBits_bitsOp (p : Bool × Bool) : opBits (bitsOp p) = p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

instance : Nonempty Op := ⟨.D⟩

/-- A letter as a two-bit gln code. -/
instance opCode : HasCode Op :=
  HasCode.comap opBits (Function.LeftInverse.injective bitsOp_opBits)
    fun p _ => ⟨bitsOp p, opBits_bitsOp p⟩

theorem size_op : Circuit.size Op = 2 := by
  rw [← Circuit.card_bitIndex]
  change Fintype.card (Unit ⊕ Unit) = 2; simp

/-- Words of one to four letters fit gln's ShortList, and their code is lossless. -/
theorem short_code_injective : Function.Injective (code (α := ShortList Op)) :=
  Circuit.code_injective

theorem size_short : Circuit.size (ShortList Op) = 12 := by simp [size_op]

/-- Separation: unbounded wire words admit no gln code, since every coded type is finite. -/
theorem no_code_for_words : IsEmpty (HasCode W) :=
  ⟨fun _ => not_finite W⟩

/-- Any Boolean function of a coded input is computed by some circuit. -/
theorem computes_any {α : Type} [HasCode α] (u : α → Bool) :
    ∃ G : Finset (α → Circuit.Bits (Fintype.card (BitIndex α))), Computes G u := by
  classical
  let e := Fintype.equivFin (BitIndex α)
  let w : α → Circuit.Bits (Fintype.card (BitIndex α)) := fun x i => code x (e.symm i)
  have hw : Function.Injective w := fun x y h => Circuit.code_injective (funext fun p => by
    have := congrFun h (e p); simpa only [w, Equiv.symm_apply_apply] using this)
  obtain ⟨F, hF⟩ := hw.surjective_comp_right u
  refine ⟨{w}, ?_⟩
  have := Computes.gate (G := {w}) (Finset.mem_singleton_self w)
    (fun i => Computes.input (e.symm i)) F
  subst hF
  exact this

/-- Compositional lowering by gln's Computes.comp. -/
theorem lower_comp {α β : Type} [HasCode α] [HasCode β] {n : ℕ}
    {G : Finset (α → Circuit.Bits n)} {H : Finset (β → Circuit.Bits n)} {u : β → Bool} {g : α → β}
    (hu : Computes H u) (hg : ∀ p, Computes G fun x => code (g x) p) :
    ∃ K : Finset (α → Circuit.Bits n), Computes K fun x => u (g x) := ⟨_, hu.comp hg⟩

/-- Whether a short word is a well-formed block. -/
def isBlock (w : W) : Bool :=
  match w.getLast? with
  | some .B => w.dropLast.all fun o => o == .D || o == .T
  | _ => false

/-- A circuit recognizes well-formed blocks among short words. -/
theorem block_circuit (σ : GrowthScale) (s : ℕ) :
    HasCircuitOfLevel 4 σ (s + 1) fun w : ShortList Op => isBlock w.1 :=
  HasCircuitOfLevel.table _ (by rw [size_short])

/-- Separation: a circuit is extensional. Two different recipes with the same input-output
behaviour are the same circuit computation. -/
theorem circuit_extensional {α : Type} [HasCode α] {n : ℕ} {G : Finset (α → Circuit.Bits n)}
    {f g : α → Bool} (h : ∀ x, f x = g x) : Computes G f ↔ Computes G g := by
  rw [funext h]

/-- By contrast the grammar keeps TB and DDB apart although both read 3. -/
theorem same_value_distinct_words :
    blockVal [true] = blockVal [false, false] ∧ encBlock [true] ≠ encBlock [false, false] := by decide

/-- A gate-free circuit can only copy or fix bits, so it cannot compute a nontrivial test. -/
theorem gateless {α : Type} [HasCode α] {n : ℕ} {u : α → Bool} (h : Computes (∅ : Finset (α → Circuit.Bits n)) u) :
    (∃ b, u = fun _ => b) ∨ ∃ p, u = fun x => code x p := by
  cases h with
  | const b => exact Or.inl ⟨b, rfl⟩
  | input p => exact Or.inr ⟨p, rfl⟩
  | gate mem _ _ => simp at mem

theorem xor_needs_gate :
    ¬ Computes (∅ : Finset (Bool × Bool → Circuit.Bits 2)) fun x => xor x.1 x.2 := by
  intro h
  rcases gateless h with ⟨b, e⟩ | ⟨p, e⟩
  · have := (congrFun e (false, false)).trans (congrFun e (true, false)).symm
    simp at this
  · rcases p with _ | _
    · have := (congrFun e (false, false)).trans (congrFun e (false, true)).symm
      simp at this
    · have := (congrFun e (false, false)).trans (congrFun e (true, false)).symm
      simp at this

/-! ## 4. Locality -/

/-- What gln's IsLocal implies: at each node the verdict depends on a fixed set of at most
P + 1 nodes. -/
theorem isLocal_dependsOn {α : Type} [HasCode α] {ℓ s w P k : ℕ} {σ : GrowthScale}
    {T : (Node k → α) → Node k → Prop} (h : IsLocal ℓ σ s w P T) (j : Node k) :
    ∃ S : Finset (Node k), S.card ≤ P + 1 ∧ ∀ x y, (∀ i ∈ S, x i = y i) → (T x j ↔ T y j) := by
  obtain ⟨M, C, _, _, δ, send, test, -, hC, -, -, rfl⟩ := h
  refine ⟨insert j (Finset.univ.image fun c => j + δ c), ?_, fun x y hxy => ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hC))
  · have h1 := hxy j (Finset.mem_insert_self _ _)
    have h2 : (fun c => send (j + δ c, x (j + δ c))) = fun c => send (j + δ c, y (j + δ c)) :=
      funext fun c => by rw [hxy _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c)))]
    simp only [h1, h2]

/-- A test that can be flipped by changing any single node is not local with fewer
neighbours than nodes. -/
theorem not_local_of_sensitive {α : Type} [HasCode α] {ℓ s w P k : ℕ} {σ : GrowthScale}
    {T : (Node k → α) → Node k → Prop} (j : Node k) (x : Node k → α)
    (hsens : ∀ i, ∃ a, ¬ (T x j ↔ T (Function.update x i a) j))
    (hP : P + 1 < 2 ^ k) : ¬ IsLocal ℓ σ s w P T := by
  intro h
  obtain ⟨S, hS, hdep⟩ := isLocal_dependsOn h j
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
    by_contra hc
    push Not at hc
    rw [Finset.eq_univ_of_forall hc, Finset.card_univ, Fintype.card_fin] at hS
    omega
  obtain ⟨a, ha⟩ := hsens i
  exact ha (hdep _ _ fun i' hi' => (Function.update_of_ne (fun e : i' = i => hi (e ▸ hi')) _ _).symm)

/-- The global test "no hold anywhere" is not local. -/
theorem global_not_local {ℓ s w P k : ℕ} {σ : GrowthScale} (hP : P + 1 < 2 ^ k) :
    ¬ IsLocal ℓ σ s w P fun (x : Node k → Bool) (_ : Node k) => ∀ i, x i = false :=
  not_local_of_sensitive 0 (fun _ => false) (fun i => ⟨true, fun h => by simpa using h.1 (fun _ => rfl) i⟩) hP

/-- A guard that reads the two nodes at fixed offsets 1 and 2 is local in gln's sense. -/
theorem fixed_offsets_local {k : ℕ} (hk : k + 3 ≤ 8) (σ : GrowthScale) :
    IsLocal 0 σ 1 1 2 fun (x : Node k → Bool) (j : Node k) => x (j + 1) = false ∧ x (j + 2) = false := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, fun c => if c then 2 else 1, fun z => z.2,
    fun z => z.2.2 false = false ∧ z.2.2 true = false, by simp, by simp, ?_, ?_, ?_⟩
  · exact HasCircuitOfLevel.table _ (by simp; omega)
  · exact HasCircuitOfLevel.table _ (by simp; omega)
  · funext x j; simp

end AssumedCircuit

#print axioms AssumedCircuit.block_prefix
#print axioms AssumedCircuit.bit_inj
#print axioms AssumedCircuit.tag_prefix
#print axioms AssumedCircuit.block_head
#print axioms AssumedCircuit.O_prefix
#print axioms AssumedCircuit.E_prefix
#print axioms AssumedCircuit.L_prefix
#print axioms AssumedCircuit.unique_parse_O
#print axioms AssumedCircuit.unique_parse_E
#print axioms AssumedCircuit.frozen_word
#print axioms AssumedCircuit.two_sorts
#print axioms AssumedCircuit.lowerO_hom
#print axioms AssumedCircuit.lowerE_hom
#print axioms AssumedCircuit.lowerL_hom
#print axioms AssumedCircuit.frozen_value
#print axioms AssumedCircuit.bitsOp_opBits
#print axioms AssumedCircuit.opBits_bitsOp
#print axioms AssumedCircuit.size_op
#print axioms AssumedCircuit.short_code_injective
#print axioms AssumedCircuit.size_short
#print axioms AssumedCircuit.no_code_for_words
#print axioms AssumedCircuit.computes_any
#print axioms AssumedCircuit.lower_comp
#print axioms AssumedCircuit.block_circuit
#print axioms AssumedCircuit.circuit_extensional
#print axioms AssumedCircuit.same_value_distinct_words
#print axioms AssumedCircuit.gateless
#print axioms AssumedCircuit.xor_needs_gate
#print axioms AssumedCircuit.isLocal_dependsOn
#print axioms AssumedCircuit.not_local_of_sensitive
#print axioms AssumedCircuit.global_not_local
#print axioms AssumedCircuit.fixed_offsets_local
