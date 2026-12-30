import Functoriality.SmallRank.Statements.SymmetricPowerDeduction.LocalParameters
import AutomorphicForms.GeneralLinear.EveryPlace.Statement
import FanForestKnowsAt

/-!
# Template substitution and gln's tensor products

Paper: §03, §05, §C.3.
gln, imported:
* Loc.tenP, Loc.parameterDim, Loc.Laws, RI.realWeilTensorDecomposition in
  Functoriality/SmallRank/Statements/SymmetricPowerDeduction/LocalParameters.lean.
  The body of tenP there is the same as the one in Challenge.lean (line 332).
* GeneralLinearForms.SatakeSystemBackground.ten in
  AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean, the tensor used by card_tensor₅.
gln, not imported (closure 58): Grand.Edge.theta in GaussianModel/AllRanks/ThetaLift/Defs.lean.
orbitSum below is a simplified model of its shape.

Modeling choices: recipes are ordered trees; a B grouping of two nonempty subrecipes is a
binary node, as in §05. The live replay covers a donor that is a single split. The toy Loc
and the orbit-sum model are ours.
-/

namespace AssumedProduct

open ShortestRouteBridge (Split Word gain leaves)
open FanForestKnowsAt
open SymmetricPowerDeduction (Loc RI)
open SymmetricPowerDeduction.Loc (tenP parameterDim)

/-! ## 1. Replication trees (§05) -/

/-- A recipe read as a replication tree. -/
inductive Plan where
  | unit
  | two (a b : Plan)
  | three (a b c : Plan)
  deriving DecidableEq, Repr

namespace Plan

def size : Plan → ℕ
  | unit => 1
  | two a b => a.size + b.size
  | three a b c => a.size + b.size + c.size

def events : Plan → ℕ
  | unit => 0
  | two a b => 1 + a.events + b.events
  | three a b c => 1 + a.events + b.events + c.events

/-- Instantiate the donor at every unit socket. -/
def subst : Plan → Plan → Plan
  | unit, u => u
  | two a b, u => two (a.subst u) (b.subst u)
  | three a b c, u => three (a.subst u) (b.subst u) (c.subst u)

theorem size_pos (p : Plan) : 0 < p.size := by
  induction p <;> simp only [size] <;> omega

theorem size_subst (p u : Plan) : (p.subst u).size = p.size * u.size := by
  induction p <;> simp_all [subst, size, add_mul]

theorem events_subst (p u : Plan) : (p.subst u).events = p.events + p.size * u.events := by
  induction p <;> simp_all [subst, size, events, add_mul] <;> omega

theorem subst_assoc (p u w : Plan) : (p.subst u).subst w = p.subst (u.subst w) := by
  induction p <;> simp_all [subst]

theorem subst_unit (p : Plan) : p.subst unit = p := by
  induction p <;> simp_all [subst]

def bin : Plan := two unit unit
def ter : Plan := three unit unit unit

/-- §03: commutativity holds of the count only. -/
theorem subst_not_comm :
    (bin.subst ter).size = (ter.subst bin).size ∧ bin.subst ter ≠ ter.subst bin ∧
      (bin.subst ter).events = 3 ∧ (ter.subst bin).events = 4 := by decide

end Plan

/-- A packet may be empty (§05). -/
def psize : Option Plan → ℕ
  | none => 0
  | some p => p.size

/-- §05: a B grouping of two nonempty subrecipes is a binary node; otherwise keep one. -/
def group : Option Plan → Option Plan → Option Plan
  | none, q => q
  | some p, none => some p
  | some p, some q => some (.two p q)

def prod (P U : Option Plan) : Option Plan :=
  match P, U with
  | some p, some u => some (p.subst u)
  | _, _ => none

theorem psize_group (P U : Option Plan) : psize (group P U) = psize P + psize U := by
  rcases P with _ | p <;> rcases U with _ | u <;> simp [group, psize, Plan.size]

theorem psize_prod (P U : Option Plan) : psize (prod P U) = psize P * psize U := by
  rcases P with _ | p <;> rcases U with _ | u <;> simp [prod, psize, Plan.size_subst]

/-! ## 2. The same rule on the live graph -/

/-- Replay a donor word at each listed socket. -/
def replay (donor : Word) (sockets : List Addr) : Word := sockets.flatMap fun _ => donor

theorem gain_replay (donor : Word) (sockets : List Addr) :
    gain (replay donor sockets) = sockets.length * gain donor := by
  induction sockets with
  | nil => simp [replay, gain]
  | cons c cs ih =>
    have app : ∀ u w : Word, gain (u ++ w) = gain u + gain w := by
      intro u w; induction u with
      | nil => simp [gain]
      | cons s u ih => simp [gain, ih, Nat.add_assoc]
    simp only [replay, List.flatMap_cons] at ih ⊢
    rw [app, ih, List.length_cons]; ring

/-- §03 on the live graph: if a history of accepted splits replays the donor once per
original socket, the count is multiplied by the donor's leaf count, whatever addresses
inside each copy were chosen. -/
theorem live_product {f g : Forest} {donor : Word} (h : Splits f (replay donor f.live) g) :
    count g = count f * leaves donor := by
  rw [h.count_eq, ShortestRouteBridge.run, gain_replay, leaves, ShortestRouteBridge.run,
    mul_add, mul_one]
  rfl

/-- Apply one split at each original socket. -/
def fillAll (s : Split) (f : Forest) (L : List Addr) : Forest := L.foldl (fun g v => splitAt g s v) f

theorem splits_fillAll (s : Split) : ∀ (L : List Addr) (f : Forest), L.Nodup →
    (∀ v ∈ L, v ∈ f.live) → Splits f (L.map fun _ => s) (fillAll s f L)
  | [], f, _, _ => Splits.nil f
  | v :: L, f, hn, hL => by
    rw [List.nodup_cons] at hn
    refine Splits.cons (hL v (by simp)) (splits_fillAll s L _ hn.2 fun w hw => ?_)
    have hne : w ≠ v := fun e => hn.1 (e ▸ hw)
    simp only [splitAt, List.mem_append]
    exact Or.inl ((List.mem_erase_of_ne hne).2 (hL w (by simp [hw])))

theorem count_fillAll {f : Forest} (h : WF f) (s : Split) :
    count (fillAll s f f.live) = count f * arity s := by
  have := (splits_fillAll s f.live f h.live_nodup fun _ => id).count_eq
  have hg : ∀ L : List Addr, gain (L.map fun _ => s) = L.length * s.gain := by
    intro L; induction L with
    | nil => simp [gain]
    | cons _ L ih => rw [List.map_cons, gain, ih, List.length_cons]; ring
  rw [this, ShortestRouteBridge.run, hg]
  cases s <;> simp [count, arity, Split.gain] <;> ring

/-! ## 3. gln's tensor of parameters -/

/-- The shared shape: for each receiver element, one copy of the donor. -/
def expand {α β γ : Type} (k : α → β → Multiset γ) (P : Multiset α) (U : Multiset β) : Multiset γ :=
  P.bind fun a => U.bind (k a)

theorem tenP_eq_expand {l : Loc} (φ ψ : l.Par) :
    tenP φ ψ = expand (fun a b => (l.ten a.1 b.1).map fun c => (c, a.2 + b.2)) φ ψ := rfl

theorem ten_eq_expand (a b : Multiset ℂ) :
    GeneralLinearForms.SatakeSystemBackground.ten a b = expand (fun x y => {x * y}) a b := by
  simp [GeneralLinearForms.SatakeSystemBackground.ten, expand]

theorem weight_expand {α β γ : Type} (k : α → β → Multiset γ) (wa : α → ℕ) (wb : β → ℕ)
    (wc : γ → ℕ) (hk : ∀ a b, ((k a b).map wc).sum = wa a * wb b) (P : Multiset α) (U : Multiset β) :
    ((expand k P U).map wc).sum = (P.map wa).sum * (U.map wb).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [expand]
  | cons a P ih =>
    have inner : ((U.bind (k a)).map wc).sum = wa a * (U.map wb).sum := by
      clear ih
      induction U using Multiset.induction_on with
      | empty => simp
      | cons b U ih => simp [hk, ih, mul_add]
    simp only [expand, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add,
      Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [inner, ih, add_mul]

/-- Under gln's dimension law, tenP multiplies dimensions, as substitution multiplies counts. -/
theorem parameterDim_tenP {l : Loc} (h : ∀ a b, ((l.ten a b).map l.dim).sum = l.dim a * l.dim b)
    (φ ψ : l.Par) : parameterDim (tenP φ ψ) = parameterDim φ * parameterDim ψ := by
  rw [tenP_eq_expand]
  exact weight_expand _ (fun a : l.Irr × ℝ => l.dim a.1) (fun a : l.Irr × ℝ => l.dim a.1) (fun a : l.Irr × ℝ => l.dim a.1)
    (fun a b => by simpa [Function.comp_def] using h a.1 b.1) φ ψ

theorem parameterDim_add {l : Loc} (φ ψ : l.Par) :
    parameterDim (φ + ψ) = parameterDim φ + parameterDim ψ := by simp [parameterDim]

/-- The count readout of a recipe is a homomorphism into gln's parameters. -/
theorem readout_hom {l : Loc} (L : l.Laws) (enc : Plan → l.Par)
    (henc : ∀ p, parameterDim (enc p) = p.size) (p u : Plan) :
    parameterDim (enc (p.subst u)) = parameterDim (tenP (enc p) (enc u)) := by
  rw [parameterDim_tenP L.dimTensor, henc, henc, henc, Plan.size_subst]

/-- Encode a count as that many copies of the unit parameter. -/
def encCount (l : Loc) (n : ℕ) : l.Par := Multiset.replicate n (l.one, 0)

theorem parameterDim_encCount {l : Loc} (h : l.dim l.one = 1) (n : ℕ) :
    parameterDim (encCount l n) = n := by simp [parameterDim, encCount, h]

theorem bind_rep_single {α β : Type} (n : ℕ) (a : α) (b : β) (f : α → Multiset β) (hf : f a = {b}) :
    (Multiset.replicate n a).bind f = Multiset.replicate n b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.replicate_succ, Multiset.cons_bind, hf, ih]; rfl

theorem tenP_encCount {l : Loc} (h : ∀ a, l.ten l.one a = {a}) (m n : ℕ) :
    tenP (encCount l m) (encCount l n) = encCount l (m * n) := by
  induction m with
  | zero => simp [encCount, tenP]
  | succ m ih =>
    have e : encCount l (m + 1) = (l.one, 0) ::ₘ encCount l m := Multiset.replicate_succ _ _
    have inner : (encCount l n).bind (fun b => (l.ten l.one b.1).map fun c => (c, (0 : ℝ) + b.2)) =
        encCount l n := by
      exact bind_rep_single n _ _ _ (by simp [h])
    rw [e, show (m + 1) * n = n + m * n by ring]
    have e2 : encCount l (n + m * n) = encCount l n + encCount l (m * n) := Multiset.replicate_add _ _ _
    rw [e2, ← ih]
    simp only [tenP, Multiset.cons_bind, inner]

theorem card_ten (a b : Multiset ℂ) :
    (GeneralLinearForms.SatakeSystemBackground.ten a b).card = a.card * b.card := by
  unfold GeneralLinearForms.SatakeSystemBackground.ten
  rw [Multiset.card_bind]
  simp [Multiset.map_const', Multiset.sum_replicate]

theorem sum_ten (a b : Multiset ℂ) :
    (GeneralLinearForms.SatakeSystemBackground.ten a b).sum = a.sum * b.sum := by
  induction a using Multiset.induction_on with
  | empty => simp [GeneralLinearForms.SatakeSystemBackground.ten]
  | cons x a ih =>
    simp only [GeneralLinearForms.SatakeSystemBackground.ten, Multiset.cons_bind,
      Multiset.sum_add, Multiset.sum_cons] at ih ⊢
    rw [ih, add_mul, Multiset.sum_map_mul_left]
    simp

/-! ## 4. Signed lanes (§05) -/

abbrev Lanes := ℕ × ℕ

def val (A : Lanes) : ℤ := (A.1 : ℤ) - A.2
def laneAdd (A C : Lanes) : Lanes := (A.1 + C.1, A.2 + C.2)
def laneNeg (A : Lanes) : Lanes := (A.2, A.1)
def laneMul (A C : Lanes) : Lanes := (A.1 * C.1 + A.2 * C.2, A.1 * C.2 + A.2 * C.1)

theorem val_laneMul (A C : Lanes) : val (laneMul A C) = val A * val C := by
  simp [val, laneMul]; ring

/-- Each occurrence becomes one character of gln's real Weil type: false for P, true for N. -/
def laneChars (A : Lanes) : Multiset RI :=
  Multiset.replicate A.1 (.inl (false, 0)) + Multiset.replicate A.2 (.inl (true, 0))

def charTen (A C : Multiset RI) : Multiset RI :=
  A.bind fun a => C.bind (RI.realWeilTensorDecomposition a)

theorem laneChars_add (A C : Lanes) : laneChars (laneAdd A C) = laneChars A + laneChars C := by
  simp only [laneChars, laneAdd, Multiset.replicate_add]; abel


theorem bind_rep (n : ℕ) (s : Bool) (C : Lanes) :
    (Multiset.replicate n (Sum.inl (s, (0 : ℝ)) : RI)).bind
      (fun a => (laneChars C).bind (RI.realWeilTensorDecomposition a)) =
    laneChars (if s then (n * C.2, n * C.1) else (n * C.1, n * C.2)) := by
  induction n with
  | zero => cases s <;> simp [laneChars]
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih]
    cases s
    · have : laneChars ((n + 1) * C.1, (n + 1) * C.2) = laneChars (laneAdd C (n * C.1, n * C.2)) := by
        congr 1; simp [laneAdd]; constructor <;> ring
      simp only [Bool.false_eq_true, ite_false]
      rw [this, laneChars_add]
      congr 1
      simp only [laneChars, Multiset.add_bind]
      rw [bind_rep_single _ _ (Sum.inl (false, 0)) _ (by simp [RI.realWeilTensorDecomposition]),
        bind_rep_single _ _ (Sum.inl (true, 0)) _ (by simp [RI.realWeilTensorDecomposition])]
    · have : laneChars ((n + 1) * C.2, (n + 1) * C.1) =
          laneChars (laneAdd (C.2, C.1) (n * C.2, n * C.1)) := by
        congr 1; simp [laneAdd]; constructor <;> ring
      simp only [ite_true]
      rw [this, laneChars_add]
      congr 1
      simp only [laneChars, Multiset.add_bind]
      rw [bind_rep_single _ _ (Sum.inl (true, 0)) _ (by simp [RI.realWeilTensorDecomposition]),
        bind_rep_single _ _ (Sum.inl (false, 0)) _ (by simp [RI.realWeilTensorDecomposition]), add_comm]

/-- The signed product of §05 is exactly gln's tensor of sign characters. -/
theorem laneChars_mul (A C : Lanes) : laneChars (laneMul A C) = charTen (laneChars A) (laneChars C) := by
  rw [charTen, show laneChars A = Multiset.replicate A.1 (.inl (false, 0)) +
    Multiset.replicate A.2 (.inl (true, 0)) from rfl, Multiset.add_bind, bind_rep, bind_rep,
    ← laneChars_add]
  rfl

/-- gln's detSign reads the parity of the negative lane. -/
theorem detSign_laneChars (A : Lanes) : SymmetricPowerDeduction.detSign (laneChars A |>.map (·, 0)) = A.2 := by
  simp [SymmetricPowerDeduction.detSign, laneChars]

/-! ## 5. Limits of the correspondence -/

/-- Under gln's laws tenP is commutative on the nose, unlike substitution of recipes. -/
theorem no_injective_hom {l : Loc} (L : l.Laws) (enc : Plan → l.Par)
    (hinj : Function.Injective enc) : ¬ ∀ p u, enc (p.subst u) = tenP (enc p) (enc u) := by
  intro h
  apply Plan.subst_not_comm.2.1
  apply hinj
  rw [h, h, L.tensorComm₂]

/-- In gln one pair of factors can produce several summands, so the number of summands of
tenP need not be the product; only the dimension is. -/
theorem pair_splits :
    (RI.realWeilTensorDecomposition (.inr (1, 0)) (.inr (1, 0))).card = 3 ∧
    ((RI.realWeilTensorDecomposition (.inr (1, 0)) (.inr (1, 0))).map RI.dim).sum = 4 := by
  constructor <;> simp [RI.realWeilTensorDecomposition, RI.D, RI.dim]

/-- Without the dimension law, tenP need not multiply anything. -/
def badLoc : Loc where
  Irr := Unit
  dim _ := 1
  one := ()
  dual := id
  ten _ _ := 0
  cu := id
  len _ := 1
  unr _ := True
  ev _ := 1
  q := 2
  Linv _ _ := 1
  eps _ _ := 1

theorem tenP_without_law : parameterDim (tenP (encCount badLoc 2) (encCount badLoc 3)) = 0 := by
  simp [tenP, encCount, badLoc, parameterDim]

/-! ## 6. The theta kernel, in a simplified model -/

/-- Shape of theta Φ g h = ∑' t, Φ (g⁻¹ * t * h): act evaluates the moved index. -/
noncomputable def orbitSum {G H T : Type} (act : G → H → T → T) (Φ : T → ℂ) (g : G) (h : H) : ℂ :=
  ∑' t : T, Φ (act g h t)

/-- Reindexing, as in gln's theta_left. -/
theorem orbitSum_reindex {G H T : Type} (act : G → H → T → T) (Φ : T → ℂ) {g g' : G} {h : H}
    (e : Equiv.Perm T) (he : ∀ t, act g' h t = act g h (e t)) :
    orbitSum act Φ g' h = orbitSum act Φ g h := by
  unfold orbitSum
  simp only [he]
  exact e.tsum_eq fun t => Φ (act g h t)

/-- On a finite index set with a product test function the kernel multiplies, like a product. -/
theorem orbitSum_prod {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    orbitSum (G := Unit) (H := Unit) (fun _ _ t => t) (fun t : Fin m × Fin n => a t.1 * b t.2) () () =
      (∑ i, a i) * ∑ j, b j := by
  simp [orbitSum, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The index set of theta is infinite (for positive sizes), and a constant nonzero test
function over an infinite index set sums to 0 in Lean's convention. A recipe always has a
finite positive count. -/
theorem theta_index_infinite {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (E : Type) [Field E] [Infinite E] :
    Infinite (Matrix (Fin m) (Fin n) E) :=
  Infinite.of_injective (fun x : E => (Matrix.of fun _ _ => x : Matrix (Fin m) (Fin n) E))
    fun _ _ hxy => congrFun (congrFun hxy ⟨0, hm⟩) ⟨0, hn⟩

theorem orbitSum_const_infinite {G H T : Type} [Infinite T] (act : G → H → T → T) (g : G) (h : H) :
    orbitSum act (fun _ => (1 : ℂ)) g h = 0 := by
  unfold orbitSum
  exact tsum_eq_zero_of_not_summable (by simp [summable_const_iff])

/-- The kernel keeps one number: permuting which index carries which value is invisible. -/
theorem orbitSum_forgets {T : Type} (Φ : T → ℂ) (e : Equiv.Perm T) :
    orbitSum (G := Unit) (H := Unit) (fun _ _ t => t) (Φ ∘ e) () () =
      orbitSum (G := Unit) (H := Unit) (fun _ _ t => t) Φ () () := e.tsum_eq Φ

end AssumedProduct

#print axioms AssumedProduct.Plan.size_pos
#print axioms AssumedProduct.Plan.size_subst
#print axioms AssumedProduct.Plan.events_subst
#print axioms AssumedProduct.Plan.subst_assoc
#print axioms AssumedProduct.Plan.subst_unit
#print axioms AssumedProduct.Plan.subst_not_comm
#print axioms AssumedProduct.psize_group
#print axioms AssumedProduct.psize_prod
#print axioms AssumedProduct.gain_replay
#print axioms AssumedProduct.live_product
#print axioms AssumedProduct.splits_fillAll
#print axioms AssumedProduct.count_fillAll
#print axioms AssumedProduct.tenP_eq_expand
#print axioms AssumedProduct.ten_eq_expand
#print axioms AssumedProduct.weight_expand
#print axioms AssumedProduct.parameterDim_tenP
#print axioms AssumedProduct.parameterDim_add
#print axioms AssumedProduct.readout_hom
#print axioms AssumedProduct.parameterDim_encCount
#print axioms AssumedProduct.bind_rep_single
#print axioms AssumedProduct.tenP_encCount
#print axioms AssumedProduct.card_ten
#print axioms AssumedProduct.sum_ten
#print axioms AssumedProduct.val_laneMul
#print axioms AssumedProduct.laneChars_add
#print axioms AssumedProduct.bind_rep
#print axioms AssumedProduct.laneChars_mul
#print axioms AssumedProduct.detSign_laneChars
#print axioms AssumedProduct.no_injective_hom
#print axioms AssumedProduct.pair_splits
#print axioms AssumedProduct.tenP_without_law
#print axioms AssumedProduct.orbitSum_reindex
#print axioms AssumedProduct.orbitSum_prod
#print axioms AssumedProduct.theta_index_infinite
#print axioms AssumedProduct.orbitSum_const_infinite
#print axioms AssumedProduct.orbitSum_forgets
