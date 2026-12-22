import DTBRCore
namespace MSC31_DiscreteHarmonic
open DTBRCore

theorem harmonic_4nbr_le_max (u a b c d M : Int)
    (hmean : 4 * u = a + b + c + d)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    u ≤ M := by omega

theorem harmonic_4nbr_ge_min (u a b c d m : Int)
    (hmean : 4 * u = a + b + c + d)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (hd : m ≤ d) :
    m ≤ u := by omega

theorem dtbr_root_to_msc31_discrete_harmonic_max_principle (w : DTBR4) (u M : Int)
    (hmean : 4 * u = w.w0 + w.w1 + w.w2 + w.w3)
    (h0 : w.w0 ≤ M) (h1 : w.w1 ≤ M) (h2 : w.w2 ≤ M) (h3 : w.w3 ≤ M) :
    u ≤ M :=
  harmonic_4nbr_le_max u w.w0 w.w1 w.w2 w.w3 M hmean h0 h1 h2 h3

end MSC31_DiscreteHarmonic
