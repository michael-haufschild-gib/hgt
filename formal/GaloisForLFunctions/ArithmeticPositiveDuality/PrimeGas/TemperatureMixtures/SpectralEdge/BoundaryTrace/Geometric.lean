import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.Dyadic

/-! # The exact integrability criterion for the partition at its convergence boundary -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries

open MeasureTheory Filter Topology

/-- The extended geometric sum includes infinite cost for a draw at the upper edge. -/
def geometric (μ : Law) (r : Level) := (1 - ENNReal.ofReal (ratio μ r))⁻¹

theorem geometric_measurable (μ : Law) : Measurable (geometric μ) :=
  (measurable_const.sub (ratio_continuous μ).measurable.ennreal_ofReal).inv

theorem integrated_geometric (μ : Law) (hr : 0 < edge μ) :
    (∫⁻ r, geometric μ r ∂(μ : Measure Level)) = ∑' k : ℕ, ENNReal.ofReal (reading μ (2^k)) := by
  let F := fun (k : ℕ) (r : Level) => ENNReal.ofReal (ratio μ r ^ k)
  have series (r : Level) : geometric μ r = ∑' k, F k r := by
    simp only [F,ENNReal.ofReal_pow (ratio_nonneg μ r),ENNReal.tsum_geometric,geometric]
  simp_rw [series]
  rw [lintegral_tsum (f := F) (fun k =>
    (((ratio_continuous μ).pow k).measurable.ennreal_ofReal).aemeasurable)]
  apply tsum_congr
  intro k
  rw [dyadic_moment μ hr]
  exact (ofReal_integral_eq_lintegral_ofReal (f := fun r : Level => ratio μ r ^ k)
    (integrable_cont μ ((ratio_continuous μ).pow k))
    (.of_forall fun r => pow_nonneg (ratio_nonneg μ r) k)).symm

theorem geometric_iff (μ : Law) (hr : 0 < edge μ) (s : ℂ) (hs : s.re=traceBoundary μ) :
    traceDomain μ s ↔ (∫⁻ r, geometric μ r ∂(μ : Measure Level)) < ⊤ := by
  rw [dyadic_iff μ hr s hs,integrated_geometric μ hr,lt_top_iff_ne_top]
  constructor
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => reading_nonneg μ (2^k)) h]
    exact ENNReal.ofReal_ne_top
  · intro h
    simpa only [ENNReal.toReal_ofReal (reading_nonneg μ _)] using ENNReal.summable_toReal h

/-- Ordinary real reciprocal, with the exceptional top level handled by its mass. -/
def gapCost (μ : Law) (r : Level) : ℝ := (1-ratio μ r)⁻¹

theorem measurable_gap (μ : Law) : Measurable (gapCost μ) :=
  (measurable_const.sub (ratio_continuous μ).measurable).inv

theorem gap_nonnegative (μ : Law) (hr : 0 < edge μ) :
    ∀ᵐ r ∂(μ : Measure Level), 0 ≤ gapCost μ r := by
  filter_upwards [ratio_le_one μ hr] with r h
  exact inv_nonneg.mpr (sub_nonneg.mpr h)

theorem atom_zero_iff (μ : Law) (hr : 0 < edge μ) :
    atom μ = 0 ↔ ∀ᵐ r ∂(μ : Measure Level), ratio μ r < 1 := by
  have null : atom μ = 0 ↔ (μ : Measure Level) {r | r.val=edge μ}=0 := by
    exact measureReal_eq_zero_iff
  rw [null]
  constructor
  · intro h
    have ne : ∀ᵐ r ∂(μ : Measure Level), r.val ≠ edge μ := by
      rw [ae_iff]
      simpa only [not_not] using h
    filter_upwards [ne,ae_le_edge μ] with r hn he
    exact (div_lt_one hr).mpr (lt_of_le_of_ne he hn)
  · intro h
    apply measure_mono_null _ (ae_iff.mp h)
    intro r hx he
    change r.val=edge μ at hx
    exact ((div_lt_one hr).mp he).ne hx

private theorem geometric_real (μ : Law) {r : Level} (hlt : ratio μ r < 1) :
    geometric μ r = ENNReal.ofReal (gapCost μ r) := by
  rw [geometric,gapCost,ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlt),
    ENNReal.ofReal_sub 1 (ratio_nonneg μ r),ENNReal.ofReal_one]

/-- Finiteness excludes a top atom and is equivalent to integrability of the inverse fractional gap. -/
theorem gap_criterion (μ : Law) (hr : 0 < edge μ) (s : ℂ) (hs : s.re=traceBoundary μ) :
    traceDomain μ s ↔ atom μ = 0 ∧ Integrable (gapCost μ) (μ : Measure Level) := by
  rw [geometric_iff μ hr s hs,atom_zero_iff μ hr]
  have integral_eq (h : ∀ᵐ r ∂(μ : Measure Level), ratio μ r < 1) :
      (∫⁻ r, geometric μ r ∂(μ : Measure Level)) =
        ∫⁻ r, ENNReal.ofReal (gapCost μ r) ∂(μ : Measure Level) :=
    lintegral_congr_ae (h.mono fun _ hr => geometric_real μ hr)
  constructor
  · intro finite
    have strict : ∀ᵐ r ∂(μ : Measure Level), ratio μ r < 1 := by
      filter_upwards [ae_lt_top (geometric_measurable μ) finite.ne,ratio_le_one μ hr] with r h le
      apply lt_of_le_of_ne le
      intro eqn
      simp only [geometric,eqn,ENNReal.ofReal_one,tsub_self,ENNReal.inv_zero,lt_self_iff_false] at h
    exact ⟨strict,(measurable_gap μ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (gap_nonnegative μ hr)).mpr ((integral_eq strict) ▸ finite)⟩
  · rintro ⟨strict,hi⟩
    rw [integral_eq strict]
    exact hi.lintegral_lt_top

#print axioms integrated_geometric
#print axioms gap_criterion
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
