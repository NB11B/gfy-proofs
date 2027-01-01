import DDClosureGeneral
import OperatorMapStage10DD

/-!
# Stage 11, Part 1 (Concrete Instantiation): Higher-Order DD Closure on `PowerSeries ℚ`

We instantiate the abstract Ore-algebra closure theory of `DDClosureGeneral` on
`PowerSeries ℚ`, obtaining general higher-order closure theorems for:
1. **Polynomial coefficients `ℚ[x]`** (`polySubring`), and
2. **Exponential-polynomial coefficients `ℚ[x, {e^{ρx} : ρ ∈ ℚ}]`** (`expPolySubring`).

For both coefficient rings `R`, we prove the denominator-clearing equivalence
(`isDD_R_iff_isDD_fracSubfield`) and deduce higher-order closure of `IsDD_R R q` under:
- Addition (`f + g`) and subtraction (`f - g`)
- Multiplication by `x` (`Mx f = x f`) and by any `r ∈ R`
- Derivative (`D f`)
- Integration (`J f`)
- General scaling (`S c f` for any `c ≠ 0`, even incommensurate with `q`)
- Hadamard integral (`H f`)
- Jackson `q`-integral (`Jq q f`, for `q ≠ 0` and `q^n ≠ 1` for `n ≥ 1`)
- Fixed points under `Mx`, `J`, and `J^2`
-/

namespace Stage11DDPowerSeries

open PowerSeries OperatorMapStage10DD Stage11DDClosure
open scoped BigOperators Classical

abbrev PS := PowerSeries ℚ
abbrev L := FractionRing PS

noncomputable abbrev ι : PS →+* L := algebraMap PS L

lemma ι_injective : Function.Injective ι := IsFractionRing.injective PS L

lemma ι_ne_zero {f : PS} (hf : f ≠ 0) : ι f ≠ 0 := by
  intro h
  exact hf (ι_injective (h.trans (map_zero ι).symm))

lemma mk_eq_div (a : PS) (b : nonZeroDivisors PS) :
    Localization.mk a b = ι a / ι b.1 := by
  have hb0 : ι b.1 ≠ 0 := ι_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  rw [eq_div_iff hb0]
  have hιb : ι b.1 = Localization.mk b.1 1 := rfl
  have hιa : ι a = Localization.mk a 1 := rfl
  rw [hιb, hιa, Localization.mk_mul, Localization.mk_eq_mk_iff]
  rw [Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

-- ============================================================================
-- Section 1: Lifting S_a and D from PowerSeries ℚ to FractionRing (PowerSeries ℚ)
-- ============================================================================

lemma S_injective (a : ℚ) (ha : a ≠ 0) : Function.Injective (S a) := by
  intro f g h
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [S, PowerSeries.coeff_rescale] at hn
  exact mul_left_cancel₀ (pow_ne_zero n ha) hn

lemma S_ne_zero {a : ℚ} (ha : a ≠ 0) {f : PS} (hf : f ≠ 0) : S a f ≠ 0 := by
  intro h
  exact hf (S_injective a ha (h.trans (map_zero (S a)).symm))

/-- Lift `S a` (`a ≠ 0`) to a ring endomorphism of `L = FractionRing (PowerSeries ℚ)`. -/
noncomputable def SL (a : ℚ) (ha : a ≠ 0) : L →+* L :=
  IsLocalization.map (M := nonZeroDivisors PS) (T := nonZeroDivisors PS) L (S a) (by
    intro y hy
    change S a y ∈ nonZeroDivisors PS
    rw [mem_nonZeroDivisors_iff_ne_zero] at hy ⊢
    exact S_ne_zero ha hy)

lemma SL_ι (a : ℚ) (ha : a ≠ 0) (f : PS) : SL a ha (ι f) = ι (S a f) :=
  IsLocalization.map_eq (M := nonZeroDivisors PS) (T := nonZeroDivisors PS) _ f

lemma SL_div (a : ℚ) (ha : a ≠ 0) (f g : PS) :
    SL a ha (ι f / ι g) = ι (S a f) / ι (S a g) := by
  rw [map_div₀, SL_ι, SL_ι]

lemma S_comp_eq (a b : ℚ) (f : PS) : S a (S b f) = S (a * b) f := by
  ext n
  simp [S, PowerSeries.coeff_rescale, mul_pow, mul_assoc]

lemma SL_comp (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (u : L) :
    SL a ha (SL b hb u) = SL (a * b) (mul_ne_zero ha hb) u := by
  induction u using Localization.induction_on with
  | H p =>
    rcases p with ⟨num, den⟩
    dsimp only
    rw [mk_eq_div, SL_div, SL_div, SL_div]
    congr 1
    · congr 1; exact S_comp_eq a b num
    · congr 1; exact S_comp_eq a b den.1

lemma SL_comm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (u : L) :
    SL a ha (SL b hb u) = SL b hb (SL a ha u) := by
  rw [SL_comp, SL_comp]
  have hab : a * b = b * a := mul_comm a b
  induction u using Localization.induction_on with
  | H p =>
    rcases p with ⟨num, den⟩
    dsimp only
    rw [mk_eq_div, SL_div, SL_div, hab]

/-- Lift `D = PowerSeries.derivative` to `L = FractionRing (PowerSeries ℚ)` via quotient rule. -/
noncomputable def DL (u : L) : L :=
  Localization.liftOn u
    (fun (num : PS) (den : nonZeroDivisors PS) =>
      (ι (D num) * ι den.1 - ι num * ι (D den.1)) / (ι den.1 * ι den.1))
    (by
      intro a₁ a₂ b₁ b₂ h
      rw [Localization.r_iff_exists] at h
      rcases h with ⟨c, hc⟩
      have hc0 : (c : PS) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have hb₁ : (b₁ : PS) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₁.2
      have hb₂ : (b₂ : PS) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
      have heq : (b₂ : PS) * a₁ = (b₁ : PS) * a₂ := mul_left_cancel₀ hc0 hc
      have hD : D ((b₂ : PS) * a₁) = D ((b₁ : PS) * a₂) := congrArg D heq
      simp only [Derivation.leibniz, smul_eq_mul] at hD
      have hιb₁ : ι b₁.1 ≠ 0 := ι_ne_zero hb₁
      have hιb₂ : ι b₂.1 ≠ 0 := ι_ne_zero hb₂
      have hιeq : ι b₂.1 * ι a₁ = ι b₁.1 * ι a₂ := by
        rw [← map_mul, ← map_mul, heq]
      have hιD : ι b₂.1 * ι (D a₁) + ι a₁ * ι (D b₂.1) =
                 ι b₁.1 * ι (D a₂) + ι a₂ * ι (D b₁.1) := by
        have := congrArg ι hD
        simpa [map_add, map_mul] using this
      field_simp [hιb₁, hιb₂]
      linear_combination ι b₁.1 * ι b₂.1 * hιD - (ι b₂.1 * ι (D b₁.1) + ι b₁.1 * ι (D b₂.1)) * hιeq)

lemma DL_mk (num : PS) (den : nonZeroDivisors PS) :
    DL (Localization.mk num den) =
      (ι (D num) * ι den.1 - ι num * ι (D den.1)) / (ι den.1 * ι den.1) :=
  Localization.liftOn_mk _ _ _ _

lemma DL_div (a b : PS) (hb : b ≠ 0) :
    DL (ι a / ι b) = (ι (D a) * ι b - ι a * ι (D b)) / (ι b * ι b) := by
  let den : nonZeroDivisors PS := ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩
  have hmk : ι a / ι b = Localization.mk a den := (mk_eq_div a den).symm
  rw [hmk, DL_mk]

lemma DL_ι (f : PS) : DL (ι f) = ι (D f) := by
  have h1 : ι f = ι f / ι 1 := by simp
  rw [h1, DL_div f 1 one_ne_zero]
  simp [map_one]

lemma DL_add (u v : L) : DL (u + v) = DL u + DL v := by
  induction u using Localization.induction_on with
  | H p =>
    induction v using Localization.induction_on with
    | H q =>
      rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
      dsimp only
      have hb₁ : (b₁ : PS) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₁.2
      have hb₂ : (b₂ : PS) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
      have hιb₁ : ι b₁.1 ≠ 0 := ι_ne_zero hb₁
      have hιb₂ : ι b₂.1 ≠ 0 := ι_ne_zero hb₂
      rw [mk_eq_div a₁ b₁, mk_eq_div a₂ b₂]
      have hsum : ι a₁ / ι b₁.1 + ι a₂ / ι b₂.1 = ι (a₁ * b₂.1 + a₂ * b₁.1) / ι (b₁.1 * b₂.1) := by
        simp only [map_add, map_mul]; field_simp [hιb₁, hιb₂]
      rw [hsum, DL_div _ _ (mul_ne_zero hb₁ hb₂), DL_div _ _ hb₁, DL_div _ _ hb₂]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
      field_simp [hιb₁, hιb₂]
      ring

lemma DL_mul (u v : L) : DL (u * v) = DL u * v + u * DL v := by
  induction u using Localization.induction_on with
  | H p =>
    induction v using Localization.induction_on with
    | H q =>
      rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
      dsimp only
      have hb₁ : (b₁ : PS) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₁.2
      have hb₂ : (b₂ : PS) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
      have hιb₁ : ι b₁.1 ≠ 0 := ι_ne_zero hb₁
      have hιb₂ : ι b₂.1 ≠ 0 := ι_ne_zero hb₂
      rw [mk_eq_div a₁ b₁, mk_eq_div a₂ b₂]
      have hprod : (ι a₁ / ι b₁.1) * (ι a₂ / ι b₂.1) = ι (a₁ * a₂) / ι (b₁.1 * b₂.1) := by
        simp only [map_mul]; field_simp [hιb₁, hιb₂]
      rw [hprod, DL_div _ _ (mul_ne_zero hb₁ hb₂), DL_div _ _ hb₁, DL_div _ _ hb₂]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      field_simp [hιb₁, hιb₂]
      ring

lemma DL_SL (a : ℚ) (ha : a ≠ 0) (u : L) :
    DL (SL a ha u) = ι (PowerSeries.C a) * SL a ha (DL u) := by
  induction u using Localization.induction_on with
  | H p =>
    rcases p with ⟨num, den⟩
    dsimp only
    have hden : (den : PS) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
    have hSden : S a den.1 ≠ 0 := S_ne_zero ha hden
    have hιden : ι (S a den.1) ≠ 0 := ι_ne_zero hSden
    rw [mk_eq_div num den, SL_div, DL_div _ _ hSden, DL_div _ _ hden]
    simp only [map_div₀, map_sub, map_mul, SL_ι]
    have hDnum : D (S a num) = PowerSeries.C a * S a (D num) := by
      rw [D_comp_S a num, PowerSeries.smul_eq_C_mul]
    have hDden : D (S a den.1) = PowerSeries.C a * S a (D den.1) := by
      rw [D_comp_S a den.1, PowerSeries.smul_eq_C_mul]
    rw [hDnum, hDden]
    simp only [map_mul]
    field_simp [hιden]

-- ============================================================================
-- Section 2: Fraction Subfield of a (D, S_q)-Stable Subring R ⊆ PowerSeries ℚ
-- ============================================================================

/-- The subfield of `L = FractionRing (PowerSeries ℚ)` generated by a subring `R ⊆ PowerSeries ℚ`:
    all quotients `ι a / ι b` with `a, b ∈ R` and `b ≠ 0`. -/
def fracSubfield (R : Subring PS) : Subfield L where
  carrier := {x : L | ∃ a b : PS, a ∈ R ∧ b ∈ R ∧ b ≠ 0 ∧ x = ι a / ι b}
  zero_mem' := ⟨0, 1, R.zero_mem, R.one_mem, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, R.one_mem, R.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
      R.add_mem (R.mul_mem ha₁ hb₂) (R.mul_mem ha₂ hb₁),
      R.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
    simp only [map_add, map_mul]
    field_simp [ι_ne_zero hb₁0, ι_ne_zero hb₂0]
  neg_mem' := by
    rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
    exact ⟨-a, b, R.neg_mem ha, hb, hb0, by simp [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
    refine ⟨a₁ * a₂, b₁ * b₂, R.mul_mem ha₁ ha₂, R.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
    simp only [map_mul]; ring
  inv_mem' := by
    rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨0, 1, R.zero_mem, R.one_mem, one_ne_zero, by simp⟩
    · exact ⟨b, a, hb, ha, ha0, by rw [inv_div]⟩

lemma ι_mem_fracSubfield {R : Subring PS} {a : PS} (ha : a ∈ R) : ι a ∈ fracSubfield R :=
  ⟨a, 1, ha, R.one_mem, one_ne_zero, by simp⟩

lemma DL_mem_fracSubfield {R : Subring PS} (hD : ∀ r ∈ R, D r ∈ R)
    {x : L} (hx : x ∈ fracSubfield R) : DL x ∈ fracSubfield R := by
  rcases hx with ⟨a, b, ha, hb, hb0, rfl⟩
  rw [DL_div a b hb0]
  refine ⟨D a * b - a * D b, b * b,
    R.sub_mem (R.mul_mem (hD a ha) hb) (R.mul_mem ha (hD b hb)),
    R.mul_mem hb hb, mul_ne_zero hb0 hb0, ?_⟩
  simp only [map_sub, map_mul]

lemma SL_mem_fracSubfield {R : Subring PS} {a : ℚ} (ha : a ≠ 0)
    (hS : ∀ r ∈ R, S a r ∈ R) {x : L} (hx : x ∈ fracSubfield R) :
    SL a ha x ∈ fracSubfield R := by
  rcases hx with ⟨num, den, hnum, hden, hden0, rfl⟩
  rw [SL_div]
  exact ⟨S a num, S a den, hS num hnum, hS den hden, S_ne_zero ha hden0, rfl⟩

/-- The `DDFieldCtx` on `fracSubfield R` when `R` contains `ℚ` and is closed under `D` and `S q`. -/
noncomputable def psFieldCtx (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R) : DDFieldCtx (fracSubfield R) where
  δ x := ⟨DL x.1, DL_mem_fracSubfield hD x.2⟩
  δ_add x y := Subtype.ext (DL_add x.1 y.1)
  δ_mul x y := Subtype.ext (DL_mul x.1 y.1)
  σ :=
    { toFun := fun x => ⟨SL q hq x.1, SL_mem_fracSubfield hq hS x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  q := ⟨ι (PowerSeries.C q), ι_mem_fracSubfield (hC q)⟩
  q_ne_zero := by
    intro h
    have hval : ι (PowerSeries.C q) = 0 := congrArg Subtype.val h
    have hC0 : PowerSeries.C q = (0 : PS) := ι_injective (hval.trans (map_zero ι).symm)
    have : q = 0 := by
      have := congrArg (PowerSeries.coeff 0) hC0
      simpa using this
    exact hq this
  δ_q := by
    apply Subtype.ext
    change DL (ι (PowerSeries.C q)) = 0
    rw [DL_ι]
    have h0 : D (PowerSeries.C q) = 0 := by ext n; simp [D]
    rw [h0, map_zero]
  σ_q := by
    apply Subtype.ext
    change SL q hq (ι (PowerSeries.C q)) = ι (PowerSeries.C q)
    rw [SL_ι]
    congr 1
    ext n
    cases n with
    | zero => simp [S, PowerSeries.coeff_rescale]
    | succ n => simp [S, PowerSeries.coeff_rescale]

/-- The `DDModuleCtx` for `L = FractionRing (PowerSeries ℚ)` over `fracSubfield R`. -/
noncomputable def psModuleCtx (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R) :
    DDModuleCtx (psFieldCtx R q hq hC hD hS) L where
  D := { toFun := DL, map_zero' := by rw [← map_zero ι, DL_ι, map_zero, map_zero], map_add' := DL_add }
  S := { toFun := SL q hq, map_zero' := map_zero _, map_add' := map_add _ }
  D_smul c m := by
    change DL (c.1 * m) = DL c.1 * m + c.1 * DL m
    exact DL_mul c.1 m
  S_smul c m := by
    change SL q hq (c.1 * m) = SL q hq c.1 * SL q hq m
    exact map_mul (SL q hq) c.1 m
  D_S m := by
    change DL (SL q hq m) = ι (PowerSeries.C q) * SL q hq (DL m)
    exact DL_SL q hq m
  one := 1
  D_one := by
    change DL 1 = 0
    rw [← map_one ι, DL_ι]
    have h0 : D (1 : PS) = 0 := by ext n; simp [D]
    rw [h0, map_zero]

lemma DL_iter_ι (a : ℕ) (f : PS) : (DL^[a]) (ι f) = ι (D^[a] f) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, DL_ι]

lemma SL_iter_ι (q : ℚ) (hq : q ≠ 0) (b : ℕ) (f : PS) :
    ((SL q hq)^[b]) (ι f) = ι ((S q)^[b] f) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, SL_ι]

-- ============================================================================
-- Section 3: Direct R-Coefficient Definition & Denominator-Clearing Equivalence
-- ============================================================================

/-- Direct power-series definition of `DD_q(R)`: `f ∈ PowerSeries ℚ` satisfies a nontrivial
    differential-dilation equation `∑_{i,j} A_{i,j} D^i S_q^j f = B` with `A_{i,j}, B ∈ R`. -/
def IsDD_R (R : Subring PS) (q : ℚ) (f : PS) : Prop :=
  ∃ (P : (ℕ × ℕ) →₀ PS) (B : PS),
    P ≠ 0 ∧ (∀ p, P p ∈ R) ∧ B ∈ R ∧
    (P.sum fun p a => a * (D^[p.1] ((S q)^[p.2] f))) = B

/-- **Denominator-clearing equivalence**: `f ∈ DD_q(R)` (with coefficients in the subring `R`)
    if and only if `ι f ∈ DD_q(Frac(R))` inside `FractionRing (PowerSeries ℚ)`. -/
theorem isDD_R_iff_isDD_fracSubfield (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    (f : PS) :
    IsDD_R R q f ↔ (psModuleCtx R q hq hC hD hS).IsDD (ι f) := by
  constructor
  · rintro ⟨P, B, hP, hPR, hBR, hEq⟩
    let PK : OreOp (fracSubfield R) :=
      P.mapRange (fun a => if ha : a ∈ R then ⟨ι a, ι_mem_fracSubfield ha⟩ else 0)
        (by simp only [R.zero_mem, ↓reduceDIte]; apply Subtype.ext; exact map_zero ι)
    have hPK_apply : ∀ p, (PK p).1 = ι (P p) := by
      intro p
      dsimp only [PK]
      rw [Finsupp.mapRange_apply]; simp only [hPR p, ↓reduceDIte]
    have hPK_ne : PK ≠ 0 := by
      intro h0
      apply hP
      apply Finsupp.ext
      intro p
      have hp : (PK p).1 = 0 := by rw [h0]; rfl
      rw [hPK_apply] at hp
      exact ι_injective (hp.trans (map_zero ι).symm)
    refine ⟨PK, ⟨ι B, ι_mem_fracSubfield hBR⟩, hPK_ne, ?_⟩
    have hsupp : PK.support = P.support := by
      ext p
      simp only [Finsupp.mem_support_iff]
      constructor
      · intro h hp; apply h; apply Subtype.ext; rw [hPK_apply, hp, map_zero]; rfl
      · intro h hp; apply h; apply ι_injective
        have := congrArg Subtype.val hp
        rw [hPK_apply] at this; exact this.trans (map_zero ι).symm
    change (PK.sum fun p c => c.1 * ((DL^[p.1]) (((SL q hq)^[p.2]) (ι f)))) = ι B * 1
    rw [mul_one, Finsupp.sum, hsupp]
    have hEq_ι := congrArg ι hEq
    rw [Finsupp.sum, map_sum] at hEq_ι
    rw [← hEq_ι]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hPK_apply, SL_iter_ι, DL_iter_ι, map_mul]
  · rintro ⟨PK, BK, hPK, hEq⟩
    have hnum_den : ∀ p : ℕ × ℕ, ∃ a b : PS, a ∈ R ∧ b ∈ R ∧ b ≠ 0 ∧ (PK p).1 = ι a / ι b :=
      fun p => (PK p).2
    choose num den hnumR hdenR hden0 hPK_eq using hnum_den
    rcases BK.2 with ⟨numB, denB, hnumBR, hdenBR, hdenB0, hBK_eq⟩
    let prodDen : PS := ∏ p ∈ PK.support, den p
    have hprodDenR : prodDen ∈ R := R.prod_mem fun p _ => hdenR p
    have hprodDen0 : prodDen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hden0 p
    let Δ : PS := denB * prodDen
    have hΔ0 : Δ ≠ 0 := mul_ne_zero hdenB0 hprodDen0
    let coeffR : (ℕ × ℕ) → PS := fun p =>
      if p ∈ PK.support then
        num p * (denB * ∏ r ∈ PK.support.erase p, den r)
      else 0
    have hcoeffR_mem : ∀ p, coeffR p ∈ R := by
      intro p
      dsimp only [coeffR]
      split_ifs
      · exact R.mul_mem (hnumR p) (R.mul_mem hdenBR (R.prod_mem fun r _ => hdenR r))
      · exact R.zero_mem
    have hcoeffR_mul : ∀ p ∈ PK.support, ι (coeffR p) = ι Δ * (PK p).1 := by
      intro p hp
      dsimp only [coeffR, Δ, prodDen]
      simp only [hp, ↓reduceIte, hPK_eq p]
      have hprod : ∏ r ∈ PK.support, den r = den p * ∏ r ∈ PK.support.erase p, den r :=
        (Finset.mul_prod_erase PK.support den hp).symm
      rw [hprod]
      simp only [map_mul]
      field_simp [ι_ne_zero (hden0 p)]
    let PR : (ℕ × ℕ) →₀ PS := Finsupp.onFinset PK.support coeffR (by
      intro p hp
      by_contra hnot
      dsimp only [coeffR] at hp
      simp only [hnot, ↓reduceIte] at hp
      exact hp rfl)
    have hPR_apply : ∀ p, PR p = coeffR p := fun p => rfl
    have hPR_ne : PR ≠ 0 := by
      have hsupp : PK.support.Nonempty := Finsupp.support_nonempty_iff.mpr hPK
      rcases hsupp with ⟨p₀, hp₀⟩
      intro h0
      have h1 : ι (PR p₀) = 0 := by rw [h0]; simp
      rw [hPR_apply, hcoeffR_mul p₀ hp₀] at h1
      have hPK0 : (PK p₀).1 ≠ 0 := by
        intro h; exact Finsupp.mem_support_iff.mp hp₀ (Subtype.ext h)
      exact mul_ne_zero (ι_ne_zero hΔ0) hPK0 h1
    let BR : PS := numB * prodDen
    have hBR_mem : BR ∈ R := R.mul_mem hnumBR hprodDenR
    have hBR_eq : ι BR = ι Δ * BK.1 := by
      dsimp only [BR, Δ]
      rw [hBK_eq]
      simp only [map_mul]
      field_simp [ι_ne_zero hdenB0]
    refine ⟨PR, BR, hPR_ne, fun p => hcoeffR_mem p, hBR_mem, ?_⟩
    apply ι_injective
    rw [hBR_eq]
    have hEq' : (∑ p ∈ PK.support, (PK p).1 * ι (D^[p.1] ((S q)^[p.2] f))) = BK.1 := by
      change (PK.sum fun p c => c.1 * ((DL^[p.1]) (((SL q hq)^[p.2]) (ι f)))) = BK.1 * 1 at hEq
      rw [mul_one, Finsupp.sum] at hEq
      rw [← hEq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [SL_iter_ι, DL_iter_ι]
    rw [← hEq', Finset.mul_sum, Finsupp.sum, map_sum]
    have hsub : PR.support ⊆ PK.support := fun p hp => by
      by_contra hnot
      have : PR p = 0 := by rw [hPR_apply]; dsimp only [coeffR]; simp only [hnot, ↓reduceIte]
      exact Finsupp.mem_support_iff.mp hp this
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_mul, hPR_apply, hcoeffR_mul p hp, mul_assoc]
    · intro p _ hpnot
      have h0 : PR p = 0 := Finsupp.notMem_support_iff.mp hpnot
      rw [h0, zero_mul, map_zero]

-- ============================================================================
-- Section 4: Concrete Coefficient Subrings: ℚ[x] and ℚ[x, {e^{ρx} : ρ ∈ ℚ}]
-- ============================================================================

/-- The polynomial subring `ℚ[x] ⊆ PowerSeries ℚ`. -/
noncomputable def polySubring : Subring PS :=
  Subring.closure (Set.range (PowerSeries.C (R := ℚ)) ∪ {PowerSeries.X})

/-- The exponential-polynomial subring `ℚ[x, {e^{ρx} : ρ ∈ ℚ}] ⊆ PowerSeries ℚ`. -/
noncomputable def expPolySubring : Subring PS :=
  Subring.closure (Set.range (PowerSeries.C (R := ℚ)) ∪ {PowerSeries.X} ∪ Set.range expSeries)

lemma C_mem_polySubring (c : ℚ) : PowerSeries.C c ∈ polySubring :=
  Subring.subset_closure (Or.inl ⟨c, rfl⟩)

lemma X_mem_polySubring : (PowerSeries.X : PS) ∈ polySubring :=
  Subring.subset_closure (Or.inr rfl)

lemma C_mem_expPolySubring (c : ℚ) : PowerSeries.C c ∈ expPolySubring :=
  Subring.subset_closure (Or.inl (Or.inl ⟨c, rfl⟩))

lemma X_mem_expPolySubring : (PowerSeries.X : PS) ∈ expPolySubring :=
  Subring.subset_closure (Or.inl (Or.inr rfl))

lemma expSeries_mem_expPolySubring (ρ : ℚ) : expSeries ρ ∈ expPolySubring :=
  Subring.subset_closure (Or.inr ⟨ρ, rfl⟩)

lemma D_C_eq_zero (c : ℚ) : D (PowerSeries.C c) = 0 := by
  ext n; simp [D]

lemma D_X_eq_one : D (PowerSeries.X : PS) = 1 := by
  ext n
  cases n with
  | zero => simp [D]
  | succ n => simp [D]

lemma S_C_eq (a c : ℚ) : S a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero => simp [S, PowerSeries.coeff_rescale]
  | succ n => simp [S, PowerSeries.coeff_rescale]

lemma S_X_eq (a : ℚ) : S a (PowerSeries.X : PS) = PowerSeries.C a * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp [S]
  | succ n =>
    cases n with
    | zero => simp [S]
    | succ n => simp [S]

lemma D_mem_polySubring : ∀ r ∈ polySubring, D r ∈ polySubring := by
  intro r hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | rfl
    · rw [D_C_eq_zero]; exact polySubring.zero_mem
    · rw [D_X_eq_one]; exact polySubring.one_mem
  | zero => rw [map_zero]; exact polySubring.zero_mem
  | one =>
    have : D (1 : PS) = 0 := by rw [← map_one PowerSeries.C, D_C_eq_zero]
    rw [this]; exact polySubring.zero_mem
  | add x y _ _ ihx ihy => rw [map_add]; exact polySubring.add_mem ihx ihy
  | neg x _ ihx => rw [map_neg]; exact polySubring.neg_mem ihx
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact polySubring.add_mem (polySubring.mul_mem hx ihy) (polySubring.mul_mem hy ihx)

lemma S_mem_polySubring (a : ℚ) : ∀ r ∈ polySubring, S a r ∈ polySubring := by
  intro r hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | rfl
    · rw [S_C_eq]; exact C_mem_polySubring c
    · rw [S_X_eq]; exact polySubring.mul_mem (C_mem_polySubring a) X_mem_polySubring
  | zero => rw [map_zero]; exact polySubring.zero_mem
  | one => rw [map_one]; exact polySubring.one_mem
  | add x y _ _ ihx ihy => rw [map_add]; exact polySubring.add_mem ihx ihy
  | neg x _ ihx => rw [map_neg]; exact polySubring.neg_mem ihx
  | mul x y _ _ ihx ihy => rw [map_mul]; exact polySubring.mul_mem ihx ihy

lemma D_mem_expPolySubring : ∀ r ∈ expPolySubring, D r ∈ expPolySubring := by
  intro r hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (⟨c, rfl⟩ | rfl) | ⟨ρ, rfl⟩
    · rw [D_C_eq_zero]; exact expPolySubring.zero_mem
    · rw [D_X_eq_one]; exact expPolySubring.one_mem
    · rw [D_expSeries, PowerSeries.smul_eq_C_mul]; exact expPolySubring.mul_mem (C_mem_expPolySubring ρ) (expSeries_mem_expPolySubring ρ)
  | zero => rw [map_zero]; exact expPolySubring.zero_mem
  | one =>
    have : D (1 : PS) = 0 := by rw [← map_one PowerSeries.C, D_C_eq_zero]
    rw [this]; exact expPolySubring.zero_mem
  | add x y _ _ ihx ihy => rw [map_add]; exact expPolySubring.add_mem ihx ihy
  | neg x _ ihx => rw [map_neg]; exact expPolySubring.neg_mem ihx
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact expPolySubring.add_mem (expPolySubring.mul_mem hx ihy) (expPolySubring.mul_mem hy ihx)

lemma S_mem_expPolySubring (a : ℚ) : ∀ r ∈ expPolySubring, S a r ∈ expPolySubring := by
  intro r hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (⟨c, rfl⟩ | rfl) | ⟨ρ, rfl⟩
    · rw [S_C_eq]; exact C_mem_expPolySubring c
    · rw [S_X_eq]; exact expPolySubring.mul_mem (C_mem_expPolySubring a) X_mem_expPolySubring
    · rw [S_expSeries]; exact expSeries_mem_expPolySubring (a * ρ)
  | zero => rw [map_zero]; exact expPolySubring.zero_mem
  | one => rw [map_one]; exact expPolySubring.one_mem
  | add x y _ _ ihx ihy => rw [map_add]; exact expPolySubring.add_mem ihx ihy
  | neg x _ ihx => rw [map_neg]; exact expPolySubring.neg_mem ihx
  | mul x y _ _ ihx ihy => rw [map_mul]; exact expPolySubring.mul_mem ihx ihy

-- ============================================================================
-- Section 5: Unified Higher-Order Closure Theorems on PowerSeries ℚ
-- ============================================================================

/-- Higher-order closure of `IsDD_R R q` under addition. -/
theorem isDD_R_add (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f g : PS} (hf : IsDD_R R q f) (hg : IsDD_R R q g) :
    IsDD_R R q (f + g) := by
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hf hg ⊢
  rw [map_add]
  exact (psModuleCtx R q hq hC hD hS).isDD_add hf hg

/-- Higher-order closure of `IsDD_R R q` under subtraction. -/
theorem isDD_R_sub (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f g : PS} (hf : IsDD_R R q f) (hg : IsDD_R R q g) :
    IsDD_R R q (f - g) := by
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hf hg ⊢
  rw [map_sub]
  exact (psModuleCtx R q hq hC hD hS).isDD_sub hf hg

/-- Higher-order closure of `IsDD_R R q` under multiplication by any `r ∈ R`. -/
theorem isDD_R_mul_mem (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {r f : PS} (hr : r ∈ R) (hf : IsDD_R R q f) :
    IsDD_R R q (r * f) := by
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hf ⊢
  rw [map_mul]
  exact (psModuleCtx R q hq hC hD hS).isDD_smul ⟨ι r, ι_mem_fracSubfield hr⟩ hf

/-- Higher-order closure of `IsDD_R R q` under `Mx` (`x · f`). -/
theorem isDD_R_Mx (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hX : (PowerSeries.X : PS) ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f : PS} (hf : IsDD_R R q f) : IsDD_R R q (Mx f) :=
  isDD_R_mul_mem R q hq hC hD hS hX hf

/-- Higher-order closure of `IsDD_R R q` under the derivative `D`. -/
theorem isDD_R_D (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f : PS} (hf : IsDD_R R q f) : IsDD_R R q (D f) := by
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hf ⊢
  rw [← DL_ι]
  exact (psModuleCtx R q hq hC hD hS).isDD_D hf

/-- Higher-order closure of `IsDD_R R q` under integration `J`. -/
theorem isDD_R_J (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f : PS} (hf : IsDD_R R q f) : IsDD_R R q (J f) := by
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hf ⊢
  apply (psModuleCtx R q hq hC hD hS).isDD_of_D
  change (psModuleCtx R q hq hC hD hS).IsDD (DL (ι (J f)))
  rw [DL_ι, D_comp_J]
  exact hf

/-- Higher-order closure of `IsDD_R R q` under general scaling `S c` for ANY `c ≠ 0`. -/
theorem isDD_R_S_c (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ a : ℚ, ∀ r ∈ R, S a r ∈ R)
    {c : ℚ} (hc : c ≠ 0) {f : PS} (hf : IsDD_R R q f) :
    IsDD_R R q (S c f) := by
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD (hS q)] at hf ⊢
  rw [← SL_ι c hc]
  let T : L →+ L := { toFun := SL c hc, map_zero' := map_zero _, map_add' := map_add _ }
  let τ : fracSubfield R →+* fracSubfield R :=
    { toFun := fun x => ⟨SL c hc x.1, SL_mem_fracSubfield hc (hS c) x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  let cK : fracSubfield R := ⟨ι (PowerSeries.C c), ι_mem_fracSubfield (hC c)⟩
  have hcK : cK ≠ 0 := by
    intro h
    have hval : ι (PowerSeries.C c) = 0 := congrArg Subtype.val h
    have hC0 : PowerSeries.C c = (0 : PS) := ι_injective (hval.trans (map_zero ι).symm)
    have : c = 0 := by
      have := congrArg (PowerSeries.coeff 0) hC0; simpa using this
    exact hc this
  have hδc : (psFieldCtx R q hq hC hD (hS q)).δ cK = 0 := by
    apply Subtype.ext
    change DL (ι (PowerSeries.C c)) = 0
    rw [DL_ι, D_C_eq_zero, map_zero]
  exact (psModuleCtx R q hq hC hD (hS q)).isDD_of_comm_scaling T τ cK hcK
    (fun k m => map_mul (SL c hc) k.1 m)
    (fun m => DL_SL c hc m)
    (fun m => SL_comm q c hq hc m)
    hδc hf

/-- Higher-order closure of `IsDD_R R q` under the Hadamard integral `H`. -/
theorem isDD_R_H (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hX : (PowerSeries.X : PS) ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f : PS} (hf : IsDD_R R q f) : IsDD_R R q (H f) := by
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hf ⊢
  let mctx := psModuleCtx R q hq hC hD hS
  apply mctx.isDD_of_D
  have hH : PowerSeries.X * D (H f) = f - PowerSeries.C (PowerSeries.coeff 0 f) := by
    ext n
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub]
      simp only [D, H, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
                 Nat.succ_ne_zero, ite_false, PowerSeries.coeff_succ_C, sub_zero]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast
      field_simp [hne]
  have hsub : mctx.IsDD (ι (f - PowerSeries.C (PowerSeries.coeff 0 f))) := by
    rw [map_sub]
    apply mctx.isDD_sub hf
    have hconst : ι (PowerSeries.C (PowerSeries.coeff 0 f)) =
        (⟨ι (PowerSeries.C (PowerSeries.coeff 0 f)),
          ι_mem_fracSubfield (hC (PowerSeries.coeff 0 f))⟩ : fracSubfield R) • mctx.one := by
      change ι (PowerSeries.C (PowerSeries.coeff 0 f)) = ι (PowerSeries.C (PowerSeries.coeff 0 f)) * 1
      ring
    rw [hconst]
    exact mctx.isDD_of_mem_K _
  rw [← hH, map_mul] at hsub
  have hXne : (⟨ι PowerSeries.X, ι_mem_fracSubfield hX⟩ : fracSubfield R) ≠ 0 := by
    intro h
    have h1 : (PowerSeries.X : PS) = 0 := ι_injective ((congrArg Subtype.val h).trans (map_zero ι).symm)
    have h2 := congrArg (PowerSeries.coeff 1) h1
    simp at h2
  have hD_eq : mctx.D (ι (H f)) =
      (⟨ι PowerSeries.X, ι_mem_fracSubfield hX⟩ : fracSubfield R)⁻¹ • (ι PowerSeries.X * ι (D (H f))) := by
    change DL (ι (H f)) = (ι PowerSeries.X)⁻¹ * (ι PowerSeries.X * ι (D (H f)))
    rw [DL_ι, inv_mul_cancel_left₀ (fun h => hXne (Subtype.ext h))]
  rw [hD_eq]
  exact mctx.isDD_smul _ hsub

/-- Higher-order closure of `IsDD_R R q` under the Jackson `q`-integral `Jq q`. -/
theorem isDD_R_Jq (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hX : (PowerSeries.X : PS) ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    (hqn : ∀ n : ℕ, 1 ≤ n → 1 - q ^ n ≠ 0) {f : PS} (hf : IsDD_R R q f) :
    IsDD_R R q (Jq q f) := by
  have hId : Jq q f - S q (Jq q f) = PowerSeries.C (1 - q) * (PowerSeries.X * f) := by
    ext n
    cases n with
    | zero =>
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
      simp [Jq, S, PowerSeries.coeff_rescale]
    | succ n =>
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [Jq, S, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
                 Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      have hne : 1 - q ^ (n + 1) ≠ 0 := hqn (n + 1) (Nat.succ_pos n)
      field_simp [hne]
  have hRHS : IsDD_R R q (PowerSeries.C (1 - q) * (PowerSeries.X * f)) :=
    isDD_R_mul_mem R q hq hC hD hS (hC (1 - q)) (isDD_R_Mx R q hq hC hX hD hS hf)
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hRHS ⊢
  apply (psModuleCtx R q hq hC hD hS).isDD_of_sub_S
  change (psModuleCtx R q hq hC hD hS).IsDD (ι (Jq q f) - SL q hq (ι (Jq q f)))
  rw [SL_ι, ← map_sub, hId]
  exact hRHS

/-- Higher-order closure under `Fix(·; Mx)`: if `g = f + x g`, then `g ∈ DD_q(R)`. -/
theorem isDD_R_fix_Mx (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hX : (PowerSeries.X : PS) ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f g : PS} (hf : IsDD_R R q f) (hfix : g = f + Mx g) :
    IsDD_R R q g := by
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hf ⊢
  have h1mx : (1 - PowerSeries.X : PS) * g = f := by
    calc (1 - PowerSeries.X) * g = g - Mx g := by simp [Mx, sub_mul]
      _ = f := (eq_sub_of_add_eq hfix.symm).symm
  have h1mxR : (1 - PowerSeries.X : PS) ∈ R := R.sub_mem R.one_mem hX
  have h1mx_ne : (1 - PowerSeries.X : PS) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp at this
  have hg_eq : ι g = (⟨ι (1 - PowerSeries.X), ι_mem_fracSubfield h1mxR⟩ : fracSubfield R)⁻¹ • ι f := by
    change ι g = (ι (1 - PowerSeries.X))⁻¹ * ι f
    rw [← h1mx, map_mul, inv_mul_cancel_left₀ (ι_ne_zero h1mx_ne)]
  rw [hg_eq]
  exact (psModuleCtx R q hq hC hD hS).isDD_smul _ hf

/-- Higher-order closure under `Fix(·; J)`: if `g = f + J g`, then `g ∈ DD_q(R)`. -/
theorem isDD_R_fix_J (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f g : PS} (hf : IsDD_R R q f) (hfix : g = f + J g) :
    IsDD_R R q g := by
  have hDf : IsDD_R R q (D f) := isDD_R_D R q hq hC hD hS hf
  have hDg : D g - g = D f := by
    have h1 : D g = D f + g := by conv_lhs => rw [hfix]; rw [map_add, D_comp_J]
    exact (eq_sub_of_add_eq h1.symm).symm
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hDf ⊢
  apply (psModuleCtx R q hq hC hD hS).isDD_of_D_sub_id
  change (psModuleCtx R q hq hC hD hS).IsDD (DL (ι g) - ι g)
  rw [DL_ι, ← map_sub, hDg]
  exact hDf

/-- Higher-order closure under `Fix(·; J^2)`: if `g = f + J (J g)`, then `g ∈ DD_q(R)`. -/
theorem isDD_R_fix_J2 (R : Subring PS) (q : ℚ) (hq : q ≠ 0)
    (hC : ∀ c : ℚ, PowerSeries.C c ∈ R)
    (hD : ∀ r ∈ R, D r ∈ R)
    (hS : ∀ r ∈ R, S q r ∈ R)
    {f g : PS} (hf : IsDD_R R q f) (hfix : g = f + J (J g)) :
    IsDD_R R q g := by
  have hD2f : IsDD_R R q (D (D f)) := isDD_R_D R q hq hC hD hS (isDD_R_D R q hq hC hD hS hf)
  have hD2g : D (D g) - g = D (D f) := by
    have h1 : D (D g) = D (D f) + g := by conv_lhs => rw [hfix]; rw [map_add, map_add, D_comp_J, D_comp_J]
    exact (eq_sub_of_add_eq h1.symm).symm
  rw [isDD_R_iff_isDD_fracSubfield R q hq hC hD hS] at hD2f ⊢
  apply (psModuleCtx R q hq hC hD hS).isDD_of_D2_sub_id
  change (psModuleCtx R q hq hC hD hS).IsDD (DL (DL (ι g)) - ι g)
  rw [DL_ι, DL_ι, ← map_sub, hD2g]
  exact hD2f

-- ============================================================================
-- Section 6: Named Corollaries for ℚ[x] and ℚ[x, {e^{ρx} : ρ ∈ ℚ}]
-- ============================================================================

/-- Higher-order `DD_q(ℚ[x])` closure under addition. -/
theorem polyDD_add {q : ℚ} (hq : q ≠ 0) {f g : PS}
    (hf : IsDD_R polySubring q f) (hg : IsDD_R polySubring q g) :
    IsDD_R polySubring q (f + g) :=
  isDD_R_add polySubring q hq C_mem_polySubring D_mem_polySubring (S_mem_polySubring q) hf hg

/-- Higher-order `DD_q(ℚ[x])` closure under `D`. -/
theorem polyDD_D {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsDD_R polySubring q f) :
    IsDD_R polySubring q (D f) :=
  isDD_R_D polySubring q hq C_mem_polySubring D_mem_polySubring (S_mem_polySubring q) hf

/-- Higher-order `DD_q(ℚ[x])` closure under `J`. -/
theorem polyDD_J {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsDD_R polySubring q f) :
    IsDD_R polySubring q (J f) :=
  isDD_R_J polySubring q hq C_mem_polySubring D_mem_polySubring (S_mem_polySubring q) hf

/-- Higher-order `DD_q(ℚ[x])` closure under `Mx`. -/
theorem polyDD_Mx {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsDD_R polySubring q f) :
    IsDD_R polySubring q (Mx f) :=
  isDD_R_Mx polySubring q hq C_mem_polySubring X_mem_polySubring D_mem_polySubring (S_mem_polySubring q) hf

/-- Higher-order `DD_q(ℚ[x])` closure under `S_c` (`c ≠ 0`). -/
theorem polyDD_S_c {q c : ℚ} (hq : q ≠ 0) (hc : c ≠ 0) {f : PS} (hf : IsDD_R polySubring q f) :
    IsDD_R polySubring q (S c f) :=
  isDD_R_S_c polySubring q hq C_mem_polySubring D_mem_polySubring S_mem_polySubring hc hf

/-- Higher-order `DD_q(ℚ[x])` closure under `H`. -/
theorem polyDD_H {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsDD_R polySubring q f) :
    IsDD_R polySubring q (H f) :=
  isDD_R_H polySubring q hq C_mem_polySubring X_mem_polySubring D_mem_polySubring (S_mem_polySubring q) hf

/-- Higher-order `DD_q(ℚ[x])` closure under `J_q`. -/
theorem polyDD_Jq {q : ℚ} (hq : q ≠ 0) (hqn : ∀ n : ℕ, 1 ≤ n → 1 - q ^ n ≠ 0)
    {f : PS} (hf : IsDD_R polySubring q f) :
    IsDD_R polySubring q (Jq q f) :=
  isDD_R_Jq polySubring q hq C_mem_polySubring X_mem_polySubring D_mem_polySubring (S_mem_polySubring q) hqn hf

/-- Higher-order `DD_q(ℚ[x, {e^{ρx}}])` closure under addition. -/
theorem expPolyDD_add {q : ℚ} (hq : q ≠ 0) {f g : PS}
    (hf : IsDD_R expPolySubring q f) (hg : IsDD_R expPolySubring q g) :
    IsDD_R expPolySubring q (f + g) :=
  isDD_R_add expPolySubring q hq C_mem_expPolySubring D_mem_expPolySubring (S_mem_expPolySubring q) hf hg

/-- Higher-order `DD_q(ℚ[x, {e^{ρx}}])` closure under `D`. -/
theorem expPolyDD_D {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsDD_R expPolySubring q f) :
    IsDD_R expPolySubring q (D f) :=
  isDD_R_D expPolySubring q hq C_mem_expPolySubring D_mem_expPolySubring (S_mem_expPolySubring q) hf

/-- Higher-order `DD_q(ℚ[x, {e^{ρx}}])` closure under `J`. -/
theorem expPolyDD_J {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsDD_R expPolySubring q f) :
    IsDD_R expPolySubring q (J f) :=
  isDD_R_J expPolySubring q hq C_mem_expPolySubring D_mem_expPolySubring (S_mem_expPolySubring q) hf

/-- Higher-order `DD_q(ℚ[x, {e^{ρx}}])` closure under `Mx`. -/
theorem expPolyDD_Mx {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsDD_R expPolySubring q f) :
    IsDD_R expPolySubring q (Mx f) :=
  isDD_R_Mx expPolySubring q hq C_mem_expPolySubring X_mem_expPolySubring D_mem_expPolySubring (S_mem_expPolySubring q) hf

/-- Higher-order `DD_q(ℚ[x, {e^{ρx}}])` closure under `S_c` (`c ≠ 0`). -/
theorem expPolyDD_S_c {q c : ℚ} (hq : q ≠ 0) (hc : c ≠ 0) {f : PS} (hf : IsDD_R expPolySubring q f) :
    IsDD_R expPolySubring q (S c f) :=
  isDD_R_S_c expPolySubring q hq C_mem_expPolySubring D_mem_expPolySubring S_mem_expPolySubring hc hf

/-- Higher-order `DD_q(ℚ[x, {e^{ρx}}])` closure under `H`. -/
theorem expPolyDD_H {q : ℚ} (hq : q ≠ 0) {f : PS} (hf : IsDD_R expPolySubring q f) :
    IsDD_R expPolySubring q (H f) :=
  isDD_R_H expPolySubring q hq C_mem_expPolySubring X_mem_expPolySubring D_mem_expPolySubring (S_mem_expPolySubring q) hf

/-- Higher-order `DD_q(ℚ[x, {e^{ρx}}])` closure under `J_q`. -/
theorem expPolyDD_Jq {q : ℚ} (hq : q ≠ 0) (hqn : ∀ n : ℕ, 1 ≤ n → 1 - q ^ n ≠ 0)
    {f : PS} (hf : IsDD_R expPolySubring q f) :
    IsDD_R expPolySubring q (Jq q f) :=
  isDD_R_Jq expPolySubring q hq C_mem_expPolySubring X_mem_expPolySubring D_mem_expPolySubring (S_mem_expPolySubring q) hqn hf

end Stage11DDPowerSeries
