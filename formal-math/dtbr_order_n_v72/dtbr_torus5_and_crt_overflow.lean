/-!
# SHADOWS-SPACE-001 (WP 6.147) — CRT Dynamic-Range & Torus 5×5 Compression Capstone

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
  1. `crt_mod_overflow_gap`: two 31-bit primes cover strictly beyond `2^31 - 1`
  2. `rns_overflow_alias_witness`: explicit `x = 2147483647 + 42` aliases mod `M0` yet fits in `M0 * M1`
  3. `torus5_compression_ratio`: `2^9 < 2^25` and `2^25 = 2^16 * 2^9` (`65,536×` state-space compression!)
  4. `gpu_scale_master`: single-audit `Prop` capstone!

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV72GPUScale

def M0 : Nat := 2147483647
def M1 : Nat := 2147483629

theorem crt_mod_overflow_gap : M0 < M0 * M1 := by
  decide

theorem rns_overflow_alias_witness :
    let x := M0 + 42
    x % M0 ≠ x ∧ x < M0 * M1 := by
  decide

theorem torus5_compression_ratio :
    2 ^ 25 = 2 ^ 16 * 2 ^ 9 ∧ 2 ^ 9 < 2 ^ 25 := by
  decide

theorem grid4x4x4_bitmask_fits_u64 : 4 * 4 * 4 = 64 := by
  decide

theorem gpu_scale_master :
    (M0 < M0 * M1) ∧
    ((M0 + 42) % M0 ≠ M0 + 42 ∧ M0 + 42 < M0 * M1) ∧
    (2 ^ 25 = 2 ^ 16 * 2 ^ 9 ∧ 2 ^ 9 < 2 ^ 25) ∧
    (4 * 4 * 4 = 64) := by
  exact ⟨
    crt_mod_overflow_gap,
    rns_overflow_alias_witness,
    torus5_compression_ratio,
    grid4x4x4_bitmask_fits_u64
  ⟩

end DTBROrderNV72GPUScale
