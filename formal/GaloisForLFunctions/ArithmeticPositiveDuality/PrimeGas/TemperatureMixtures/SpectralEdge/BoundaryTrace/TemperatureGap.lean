import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.Geometric

/-! # Reciprocal distance from the hottest inverse temperature -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries

open MeasureTheory

private def logCost (μ : Law) (r : Level) := (-Real.log (ratio μ r))⁻¹

/-- Reciprocal inverse-temperature difference. The vacuum endpoint contributes zero. -/
def inverseTemperatureGap (μ : Law) (r : Level) := energy 2 / Real.log (edge μ/r.val)

private theorem physical_gap (μ : Law) (r : Level) :
    inverseTemperatureGap μ r = energy 2 * logCost μ r := by
  rw [inverseTemperatureGap,logCost,ratio,← Real.log_inv,inv_div,div_eq_mul_inv]

/-- The inverse logarithmic gap and inverse fractional gap differ by at most one. -/
private theorem scalar_bounds {t : ℝ} (ht : 0 ≤ t) (h : t < 1) :
    0 ≤ (-Real.log t)⁻¹ ∧ (-Real.log t)⁻¹ ≤ (1-t)⁻¹ ∧ (1-t)⁻¹ ≤ 1+(-Real.log t)⁻¹ := by
  rcases ht.eq_or_lt with hz | hp
  · subst t; simp
  have hg := sub_pos.mpr h
  have hl := neg_pos.mpr (Real.log_neg hp h)
  have small : 1-t ≤ -Real.log t := by linarith only [Real.log_le_sub_one_of_pos hp]
  have large : t * (-Real.log t) ≤ 1-t := calc
    t * (-Real.log t) ≤ t*(t⁻¹-1) := mul_le_mul_of_nonneg_left
      (by linarith only [Real.one_sub_inv_le_log_of_pos hp]) hp.le
    _ = 1-t := by rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one]
  have frac : t/(1-t) ≤ 1/(-Real.log t) := (div_le_div_iff₀ hg hl).mpr (by simpa only [one_mul] using large)
  refine ⟨(inv_pos.mpr hl).le,?_,?_⟩
  · simpa only [one_div] using (div_le_div_of_nonneg_left zero_le_one hg small)
  · calc
      (1-t)⁻¹ = 1+t/(1-t) := by field_simp [hg.ne']; ring
      _ ≤ _ := add_le_add le_rfl (by simpa only [one_div] using frac)

private theorem integrable_log_iff (μ : Law) (strict : ∀ᵐ r ∂(μ : Measure Level), ratio μ r < 1) :
    Integrable (gapCost μ) (μ : Measure Level) ↔ Integrable (logCost μ) (μ : Measure Level) := by
  have meas : Measurable (logCost μ) := ((Real.measurable_log.comp (ratio_continuous μ).measurable).neg).inv
  constructor
  · intro hi
    apply hi.mono' meas.aestronglyMeasurable
    filter_upwards [strict] with r h
    have bounds := scalar_bounds (ratio_nonneg μ r) h
    rw [Real.norm_of_nonneg (show 0 ≤ logCost μ r from bounds.1)]
    exact bounds.2.1
  · intro hi
    apply ((integrable_const (μ := (μ : Measure Level)) (1:ℝ)).add hi).mono' (measurable_gap μ).aestronglyMeasurable
    filter_upwards [strict] with r h
    have bounds := scalar_bounds (ratio_nonneg μ r) h
    rw [Real.norm_of_nonneg (show 0 ≤ gapCost μ r from (inv_pos.mpr (sub_pos.mpr h)).le)]
    exact bounds.2.2

/-- At the partition boundary the reciprocal temperature gap has finite mean and the highest
temperature has zero mass exactly when the Gibbs operator has an absolute partition sum. -/
theorem inverse_gap_criterion (μ : Law) (hr : 0 < edge μ) (s : ℂ) (hs : s.re=traceBoundary μ) :
    traceDomain μ s ↔ atom μ=0 ∧ Integrable (inverseTemperatureGap μ) (μ : Measure Level) := by
  rw [gap_criterion μ hr s hs]
  apply and_congr_right
  intro ha
  rw [integrable_log_iff μ ((atom_zero_iff μ hr).mp ha)]
  have eqn : inverseTemperatureGap μ = fun r => energy 2 * logCost μ r := funext (physical_gap μ)
  rw [eqn]
  constructor
  · exact fun hi => hi.const_mul _
  · intro hi
    have scaled := hi.const_mul (energy 2)⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ log_two_pos.ne',one_mul] using scaled

#print axioms inverse_gap_criterion
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
