import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly.Grouping

/-! # Repeated copies of one prime detect the sign of the exponent shift -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly

open Finset

private theorem increasing {a x : ℝ} (ha : 1≤a) (hx : 0<x) {m n : ℕ} {d : ℕ × ℕ} (hd : d∈counts m n) :
    separate x m n d*(separate x m n d)^(a-1) ≤ separate x m n d*(merged x m n d)^(a-1) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (separate_pos hx hd).le (separate_le hx hd) (sub_nonneg.mpr ha))
    (separate_pos hx hd).le

private theorem decreasing {a x : ℝ} (ha : a≤1) (hx : 0<x) {m n : ℕ} {d : ℕ × ℕ} (hd : d∈counts m n) :
    separate x m n d*(merged x m n d)^(a-1) ≤ separate x m n d*(separate x m n d)^(a-1) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (separate_pos hx hd) (separate_le hx hd) (sub_nonpos.mpr ha))
    (separate_pos hx hd).le

theorem row_super {a x : ℝ} (ha : 1≤a) (hx : 0<x) (m n : ℕ) :
    row a x m*row a x n ≤ row a x (m+n) := by
  rw [separate_sum a hx,merged_sum a hx]
  exact sum_le_sum fun _ hd => increasing ha hx hd

theorem row_sub {a x : ℝ} (ha : a≤1) (hx : 0<x) (m n : ℕ) :
    row a x (m+n) ≤ row a x m*row a x n := by
  rw [separate_sum a hx,merged_sum a hx]
  exact sum_le_sum fun _ hd => decreasing ha hx hd

/-- When both groups contain the prime, forgetting its origin strictly increases the powered
normalization above exponent one. -/
theorem row_super_strict {a x : ℝ} (ha : 1<a) (hx : 0<x) {m n : ℕ} (hm : 0 < m) (hn : 0<n) :
    row a x m*row a x n < row a x (m+n) := by
  rw [separate_sum a hx,merged_sum a hx]
  obtain ⟨d,hd,lt⟩ := collision hx hm hn
  exact sum_lt_sum (fun _ h => increasing ha.le hx h)
    ⟨d,hd,mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (separate_pos hx hd).le lt (sub_pos.mpr ha)) (separate_pos hx hd)⟩

/-- The same collision strictly decreases the powered normalization below exponent one,
including when the exponent is zero or negative. -/
theorem row_sub_strict {a x : ℝ} (ha : a<1) (hx : 0<x) {m n : ℕ} (hm : 0 < m) (hn : 0<n) :
    row a x (m+n) < row a x m*row a x n := by
  rw [separate_sum a hx,merged_sum a hx]
  obtain ⟨d,hd,lt⟩ := collision hx hm hn
  exact sum_lt_sum (fun _ h => decreasing ha.le hx h)
    ⟨d,hd,mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (separate_pos hx hd) lt (sub_neg.mpr ha)) (separate_pos hx hd)⟩

#print axioms row_super_strict
#print axioms row_sub_strict

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly
