import GaloisForLFunctions.goldbach.CircleMethod.ShortGridScale
import GaloisForLFunctions.goldbach.OddCharacters.AlmostAllChiralCancellation
import GaloisForLFunctions.BezoutValuationIncidence.SingularSeries.UniformLowerBound

/-!
# Density and overlap for almost equal primes

Use the Ramanujan approximation at the outer scale `K^3000`. Keeping the
full singular series in the main term recovers the dependence of the
number of representations on the odd prime divisors of the target.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Filter Finset Intervals LiLiu
open GaloisForLFunctions.BezoutValuationIncidence

noncomputable section
set_option autoImplicit false

/-- The positive even Goldbach density inherits the even-gap product bound. -/
theorem density_minimum {M : ℕ} (he : Even M) (hm : 2 ≤ M) :
    9 / 8 ≤ singularSeries M := by
  rw [OddCharacters.singularSeries_eq_hardyLittlewoodSingularSeries (by omega) he]
  obtain ⟨k, hk⟩ := he
  rw [show M = 2 * (k - 1 + 1) by omega]
  exact hardyLittlewoodSingularSeries_even_ge_nine_eighths _

/-- Relative lower bound, uniform in both the even target and the cutoff
above `X^(1/8)`. -/
theorem eventually_relative_density :
    ∀ᶠ X : ℕ in atTop, ∀ {K M : ℕ}, (X : ℝ) ^ (1 / 8 : ℝ) ≤ K →
      Even M → 2 ≤ M → M ≤ X →
      999 / 1000 * singularSeries M ≤
        (∑ q ∈ Icc 1 K, amplitude q ^ 2 * ramanujanSum q M).re := by
  obtain ⟨T, hT⟩ := OddCharacters.exists_abs_truncatedRamanujan_sub_singularSeries_le
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 1,
    eventually_pow_ge 1000 (show (0 : ℝ) < 1 / 35000 by norm_num)] with X ht hx hp
  intro K M hk he hm hmx
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hlarge : X ≤ K ^ 3000 := by
    have h : (X : ℝ) ≤ (K : ℝ) ^ 3000 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hk 3000)
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
      exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hX (by norm_num))
    exact_mod_cast h
  have herr : ((K ^ 3000 : ℕ) : ℝ) ^ (-(1 / 35000 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hp.trans (Real.rpow_le_rpow
      (Nat.cast_nonneg X) (Nat.cast_le.mpr hlarge) (by norm_num)))
  have h := (hT _ (ht.trans hlarge) M he hm (by omega)).trans herr
  have hc : ⌊((K ^ 3000 : ℕ) : ℝ) ^ (1 / 3000 : ℝ)⌋₊ = K := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg K),
      show (↑(3000 : ℕ) : ℝ) * (1 / 3000) = 1 by norm_num, Real.rpow_one, Nat.floor_natCast]
  rw [hc] at h
  simp only [amplitude, div_pow]
  linarith only [(abs_le.mp h).1, density_minimum he hm]

theorem eventually_long_window :
    ∀ᶠ X : ℕ in atTop, 2000 ≤ width X ∧ 899 / 1000 * gap X ≤ width X := by
  filter_upwards [eventually_pow_ge 3000 (by norm_num : (0 : ℝ) < 1 - 1 / 25000)]
    with X h
  change 3000 ≤ gap X at h
  have hf : 9 / 10 * gap X < (width X : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨by exact_mod_cast (show (2000 : ℝ) ≤ width X by linarith only [h, hf]),
    by linarith only [h, hf]⟩

/-- Above the last thousandth of a window, almost every first index
has its complementary index in the same window. -/
theorem terminal_overlap {H m : ℕ} (hh : 2000 ≤ H)
    (hl : 3 * H - H / 1000 ≤ m) (hu : m ≤ 3 * H + 1) :
    998 / 1000 * (H : ℝ) ≤ dyadicTentCount H m := by
  have he : (Ioc H (2 * H - H / 1000 - 1)).card ≤ dyadicTentCount H m := by
    refine card_le_card_of_injOn (fun n => (n, m - n)) ?_ ?_
    · intro n hn
      obtain ⟨hn, hn'⟩ := mem_Ioc.mp hn
      apply mem_filter.mpr
      change (n, m - n) ∈ (Ioc H (2 * H)) ×ˢ (Ioc H (2 * H)) ∧ n + (m - n) = m
      simp only [mem_product, mem_Ioc]
      omega
    · exact fun _ _ _ _ e => (Prod.mk.inj e).1
  rw [Nat.card_Ioc] at he
  have hnat : 998 * H ≤ 1000 * dyadicTentCount H m := by omega
  have hreal : 998 * (H : ℝ) ≤ 1000 * (dyadicTentCount H m : ℝ) := by exact_mod_cast hnat
  linarith only [hreal]

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
