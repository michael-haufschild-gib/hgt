import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes.Digits
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Finite sums of smooth observations of square-position digits have zero length -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes

open Set Filter MeasureTheory Finset
open scoped Topology ENNReal

private def extend {N : ℕ} (w : Fin N → Bool) (j : ℕ) : Bool :=
  if h : j < N then w ⟨j,h⟩ else false

private theorem decay {k N : ℕ} (large : k + 1 ≤ N) :
    (2 : ℝ) ^ (N * k) * (3 ^ (N ^ 2))⁻¹ ≤ (3⁻¹ : ℝ) ^ N := by
  rw [inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (3 : ℝ) ^ (N * k) * 3 ^ N :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    _ = 3 ^ (N * k + N) := (pow_add _ _ _).symm
    _ ≤ 3 ^ (N ^ 2) := pow_le_pow_right₀ (by norm_num)
      (by simpa only [sq, Nat.mul_succ] using Nat.mul_le_mul_left N large)

/-- A bounded derivative on the time interval gives a uniform bound on the total
length of the image of all k-tuples of binary prefixes. -/
theorem sum_image_null {k : ℕ} (g : Fin k → ℝ → ℝ)
    (smooth : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 3 4)) :
    volume (range (fun x : Fin k → Bits => ∑ i, g i (sample (x i)))) = 0 := by
  classical
  choose K lip using fun i => (smooth i).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  let C : ℝ := ∑ i, (K i : ℝ)
  have nonneg : 0 ≤ C := sum_nonneg fun i _ => (K i).coe_nonneg
  let E := range (fun x : Fin k → Bits => ∑ i, g i (sample (x i)))
  have bound (N : ℕ) (large : k + 1 ≤ N) : volume E ≤ ENNReal.ofReal ((2*C) * (3⁻¹ : ℝ)^N) := by
    let radius := C * ((3 : ℝ) ^ (N ^ 2))⁻¹
    let center (w : Fin k → Fin N → Bool) := ∑ i, g i (sample (extend (w i)))
    let box (w : Fin k → Fin N → Bool) := Icc (center w - radius) (center w + radius)
    have cover : E ⊆ ⋃ w, box w := by
      rintro _ ⟨x, rfl⟩
      let w (i : Fin k) (j : Fin N) := x i j.val
      apply mem_iUnion.mpr
      refine ⟨w, ?_⟩
      have close (i : Fin k) : |g i (sample (x i)) - g i (sample (extend (w i)))| ≤ (K i : ℝ) * ((3 : ℝ) ^ (N ^ 2))⁻¹ := by
        have h := (lip i).dist_le_mul _ (sample_mem (x i)) _ (sample_mem (extend (w i)))
        rw [Real.dist_eq, Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left (prefix_bound (fun j hj => by simp only [w, extend, dif_pos hj])) (K i).coe_nonneg)
      have total : |(∑ i, g i (sample (x i))) - center w| ≤ radius := by
        dsimp only [center]
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => close i)).trans_eq (sum_mul ..).symm)
      obtain ⟨lower, upper⟩ := abs_le.mp total
      exact ⟨by linarith only [lower], by linarith only [upper]⟩
    have length (w) : volume (box w) = ENNReal.ofReal (2 * radius) := by
      dsimp only [box]
      rw [Real.volume_Icc, show center w + radius - (center w - radius) = 2 * radius by ring]
    calc
      volume E ≤ volume (⋃ w, box w) := measure_mono cover
      _ ≤ ∑ w, volume (box w) := measure_iUnion_fintype_le _ _
      _ = ENNReal.ofReal ((2 : ℝ)^(N*k)) * ENNReal.ofReal (2*radius) := by
        simp only [length, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (((2 : ℝ)^(N*k)) * (2*radius)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        change (2 : ℝ)^(N*k) * (2*(C*_)) ≤ _
        calc
          _ = (2*C) * ((2 : ℝ)^(N*k) * (3^(N^2))⁻¹) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (decay large) (by positivity))
  have limit : Tendsto (fun N : ℕ => ENNReal.ofReal (2*C*(3⁻¹ : ℝ)^N)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)).const_mul (2*C)
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto limit (eventually_atTop.mpr ⟨k+1,bound⟩))

#print axioms sum_image_null

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes
