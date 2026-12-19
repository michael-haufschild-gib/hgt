import GaloisForLFunctions.goldbach.CircleMethod.ShortGridCharacters

/-!
# Scales for almost equal Goldbach primes

The length of the grid tracks the allowed prime gap. The numerator
radius is slightly larger than the denominator cutoff, so completing
the model costs a vanishing fraction of the main term.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Filter Finset Intervals
open GaloisForLFunctions.PrimeExponentialSums

noncomputable section
set_option autoImplicit false

/-- Allowed difference between the primes for target `X`. -/
def gap (X : ℕ) : ℝ := (X : ℝ) ^ (1 - 1 / 25000 : ℝ)

/-- Length of the prime interval covering the terminal block. -/
def width (X : ℕ) : ℕ := ⌊9 / 10 * gap X⌋₊

/-- Translate a prime interval centered at `X/2` to `(width,2*width]`. -/
def shift (X : ℕ) : ℕ := (X - width X) / 2 - width X

/-- Maximum denominator of a major arc. -/
def level (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1250402 / 10000000 : ℝ)⌋₊

/-- The width in the frequency variable at denominator `q` is `radius / q / width`. -/
def radius (X : ℕ) : ℝ := (X : ℝ) ^ (1250405 / 10000000 : ℝ)

theorem gap_nonneg (X : ℕ) : 0 ≤ gap X := by unfold gap; positivity

theorem gap_mono {M X : ℕ} (hm : M ≤ X) : gap M ≤ gap X :=
  Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hm) (by norm_num)

theorem width_upper (X : ℕ) : (width X : ℝ) ≤ 9 / 10 * gap X :=
  Nat.floor_le (mul_nonneg (by norm_num) (gap_nonneg X))

theorem width_le (X : ℕ) : (width X : ℝ) ≤ gap X :=
  (width_upper X).trans (mul_le_of_le_one_left (gap_nonneg X) (by norm_num))

theorem eventually_width :
    ∀ᶠ X : ℕ in atTop, 89 / 100 * gap X ≤ (width X : ℝ) ∧ 6 ≤ width X ∧
      20 * width X ≤ X := by
  filter_upwards [eventually_pow_ge 100 (show (0 : ℝ) < 1 - 1 / 25000 by norm_num),
    eventually_scale (by norm_num : (0 : ℝ) < 20) (by norm_num : (1 : ℝ) - 1 / 25000 < 1)]
    with X hg hu
  change 100 ≤ gap X at hg
  rw [Real.rpow_one] at hu
  change 20 * gap X ≤ (X : ℝ) at hu
  have hf : 9 / 10 * gap X < (width X : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨by linarith only [hf, hg], ?_, ?_⟩
  · exact_mod_cast (show (6 : ℝ) ≤ width X by linarith only [hf, hg])
  · exact_mod_cast (show 20 * (width X : ℝ) ≤ X by linarith only [hu, width_le X])

theorem eventually_window :
    ∀ᶠ X : ℕ in atTop, X ≤ 3 * (shift X + width X) ∧
      4294967296 ≤ shift X + width X ∧ shift X + 2 * width X < X := by
  filter_upwards [eventually_width, eventually_ge_atTop 15000000000] with X hw hx
  unfold shift
  omega

theorem level_upper (X : ℕ) : (level X : ℝ) ≤ (X : ℝ) ^ (1250402 / 10000000 : ℝ) :=
  Nat.floor_le (by positivity)

theorem level_le_radius {X : ℕ} (hx : 1 ≤ X) : (level X : ℝ) ≤ radius X :=
  (level_upper X).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num))

theorem radius_pos {X : ℕ} (hx : 1 ≤ X) : 0 < radius X :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hx) _

theorem eventually_level :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (1250401 / 10000000 : ℝ) ≤ level X ∧ 1 ≤ level X := by
  filter_upwards [eventually_ge_atTop 1, eventually_scale (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1250401 / 10000000 : ℝ) < 1250402 / 10000000)] with X hx h
  have h1 := Real.one_le_rpow (show (1 : ℝ) ≤ X by exact_mod_cast hx)
    (show (0 : ℝ) ≤ 1250401 / 10000000 by norm_num)
  have hf : (X : ℝ) ^ (1250402 / 10000000 : ℝ) < (level X : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hl : (X : ℝ) ^ (1250401 / 10000000 : ℝ) ≤ level X := by linarith only [h, hf, h1]
  exact ⟨hl, by exact_mod_cast h1.trans hl⟩

/-- The larger arcs of uniform half-width `radius / width` are disjoint too. -/
theorem eventually_separation :
    ∀ᶠ X : ℕ in atTop, 2 * (level X : ℝ) ^ 2 * radius X < width X ∧ radius X ≤ width X := by
  filter_upwards [eventually_ge_atTop 1, eventually_width, eventually_level,
    eventually_scale (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (3751209 / 10000000 : ℝ) < 1 - 1 / 25000)] with X hx hw hl hs
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  have hv := radius_pos hx
  have h1 : (1 : ℝ) ≤ level X := by exact_mod_cast hl.2
  have h2 : 1 ≤ (level X : ℝ) ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one h1 2
  have hu : 2 * (level X : ℝ) ^ 2 * radius X < width X := by
    calc
      _ ≤ 2 * ((X : ℝ) ^ (1250402 / 10000000 : ℝ)) ^ 2 * radius X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (level_upper X) 2) (by norm_num)) hv.le
      _ = 2 * (X : ℝ) ^ (3751209 / 10000000 : ℝ) := by
        rw [radius, mul_assoc, ← Real.rpow_mul_natCast hx'.le, ← Real.rpow_add hx']
        norm_num
      _ < width X := by
        change 4 * _ ≤ gap X at hs
        have hg : 0 < gap X := Real.rpow_pos_of_pos hx' _
        linarith only [hs, hw.1, hg]
  have hv' := mul_le_mul_of_nonneg_right h2 hv.le
  exact ⟨hu, by linarith only [hu, hv', hv]⟩

theorem eventually_level_le :
    ∀ᶠ X : ℕ in atTop, level X ≤ width X := by
  filter_upwards [eventually_ge_atTop 1, eventually_separation] with X hx hs
  exact Nat.cast_le.mp ((level_le_radius hx).trans hs.2)

/-- Realize any integer cutoff exactly in the truncated singular-series
theorem by changing its outer scale. -/
private theorem cutoff_power (K : ℕ) : cutoff (K ^ 3000) = K := by
  rw [cutoff, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg K),
    show (↑(3000 : ℕ) : ℝ) * (1 / 3000) = 1 by norm_num, Real.rpow_one, Nat.floor_natCast]

private theorem eventually_large_power : ∀ᶠ X : ℕ in atTop, X ≤ level X ^ 3000 := by
  filter_upwards [eventually_ge_atTop 1, eventually_level] with X hx hl
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have h : (X : ℝ) ≤ (level X : ℝ) ^ 3000 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl.1 3000)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    exact (Real.rpow_one (X : ℝ)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num))
  exact_mod_cast h

theorem eventually_singular :
    ∀ᶠ X : ℕ in atTop, ∀ {M : ℕ}, Even M → 2 ≤ M → M ≤ X →
      1 / 2 ≤ (∑ q ∈ Icc 1 (level X), amplitude q ^ 2 * ramanujanSum q M).re := by
  obtain ⟨N, hN⟩ := exists_truncated_singular_series_ge_half
  filter_upwards [eventually_ge_atTop N, eventually_large_power] with X hx hk
  intro M he hm hmx
  have h := hN _ (hx.trans hk) M he hm (hmx.trans (hk.trans (by omega)))
  rw [← cutoff_power (level X)]
  simpa only [cutoff, amplitude, div_pow] using h

theorem eventually_log_level :
    ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log X ∧ 1 + Real.log (level X) ≤ 2 * Real.log X := by
  filter_upwards [eventually_level_le, eventually_level, eventually_width,
    eventually_ge_atTop 3] with X hk hl hw hx
  have ht := one_le_log_of_three_le hx
  have h := Real.log_le_log (Nat.cast_pos.mpr hl.2)
    (Nat.cast_le.mpr (hk.trans (show width X ≤ X by omega)))
  exact ⟨ht, by linarith only [ht, h]⟩

/-- Margin for replacing the prime square by its model on every major arc. -/
theorem eventually_energy_margin :
    ∀ᶠ X : ℕ in atTop,
      662 * radius X ^ 2 * err X ^ 2 * (4 * (1 + Real.log (level X))) * Real.log X ^ 2 ≤
        (width X : ℝ) ^ 2 / 100000000 := by
  filter_upwards [eventually_ge_atTop 1, eventually_width, eventually_log_level,
    eventually_absorb (by norm_num : (0 : ℝ) < 1000000000000)
      (by norm_num : (19999190 / 10000000 : ℝ) < (1 - 1 / 25000) * 2) 3]
    with X hx hw hl hb
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  have hg : 0 ≤ gap X := gap_nonneg X
  have hs := pow_le_pow_left₀ (by positivity) hw.1 2
  have ht : radius X ^ 2 * err X ^ 2 = (X : ℝ) ^ (19999190 / 10000000 : ℝ) := by
    rw [radius, err, ← Real.rpow_mul_natCast hx'.le, ← Real.rpow_mul_natCast hx'.le,
      ← Real.rpow_add hx']
    norm_num
  rw [← ht, Real.rpow_mul hx'.le, Real.rpow_two] at hb
  change 1000000000000 * _ * _ ≤ gap X ^ 2 at hb
  calc
    _ ≤ 662 * radius X ^ 2 * err X ^ 2 * (4 * (2 * Real.log X)) * Real.log X ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl.2 (by norm_num)) (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      have hz := sq_nonneg (gap X)
      linarith only [hb, hs, hz]

/-- Margin for the total geometric tails after completing the arcs. -/
theorem eventually_tail_margin :
    ∀ᶠ X : ℕ in atTop, (level X : ℝ) / radius X * (4 * (1 + Real.log (level X))) ≤
      1 / 1000 := by
  filter_upwards [eventually_ge_atTop 1, eventually_log_level,
    eventually_absorb (by norm_num : (0 : ℝ) < 8000)
      (by norm_num : (1250402 / 10000000 : ℝ) < 1250405 / 10000000) 1] with X hx hl hb
  have hv := radius_pos hx
  rw [pow_one] at hb
  change 8000 * _ * _ ≤ radius X at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hv]
  calc
    _ ≤ (X : ℝ) ^ (1250402 / 10000000 : ℝ) * (4 * (2 * Real.log X)) := by
      refine mul_le_mul (level_upper X) (mul_le_mul_of_nonneg_left hl.2 (by norm_num))
        (mul_nonneg (by norm_num) (add_nonneg zero_le_one (Real.log_natCast_nonneg _)))
        (by positivity)
    _ ≤ _ := by linarith only [hb]

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
