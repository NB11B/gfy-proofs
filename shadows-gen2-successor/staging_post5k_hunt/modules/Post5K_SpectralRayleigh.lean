import DTBRCore
namespace Post5K_SpectralRayleigh
open DTBRCore

private theorem sq_nn (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg h' h'

def lapForm : List (Int × Int) → Int
  | [] => 0
  | (x, y) :: rest => (x - y) * (x - y) + lapForm rest

def nodeEnergy2 : List (Int × Int) → Int
  | [] => 0
  | (x, y) :: rest => 2 * (x * x + y * y) + nodeEnergy2 rest

theorem lapForm_psd (es : List (Int × Int)) : 0 ≤ lapForm es := by
  induction es with
  | nil => decide
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    exact Int.add_nonneg (sq_nn (x - y)) ih

theorem lapForm_append (a b : List (Int × Int)) :
    lapForm (a ++ b) = lapForm a + lapForm b := by
  induction a with
  | nil => simp [lapForm]
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    simp only [List.cons_append, lapForm, ih]; omega

theorem lapForm_const_zero (es : List (Int × Int)) (h : ∀ e ∈ es, e.1 = e.2) :
    lapForm es = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    have hxy : x = y := h (x, y) (List.mem_cons_self ..)
    have hrest : ∀ e' ∈ rest, e'.1 = e'.2 := fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [lapForm, hxy, Int.sub_self, Int.mul_zero, Int.zero_add]
    exact ih hrest

theorem lapForm_rayleigh_ub (es : List (Int × Int)) :
    lapForm es ≤ nodeEnergy2 es := by
  induction es with
  | nil => decide
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    have hsq : 0 ≤ (x + y) * (x + y) := sq_nn (x + y)
    have heq : 2 * (x * x + y * y) - (x - y) * (x - y) = (x + y) * (x + y) := by grind
    simp only [lapForm, nodeEnergy2]; omega

theorem lapForm_shift_inv (s : Int) (es : List (Int × Int)) :
    lapForm (es.map (fun e => (e.1 + s, e.2 + s))) = lapForm es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    simp only [List.map_cons, lapForm, ih]
    have : (x + s) - (y + s) = x - y := by omega
    rw [this]

end Post5K_SpectralRayleigh
