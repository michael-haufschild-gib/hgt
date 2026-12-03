import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.Bounded

/-! # Convergence boundary of the mixed prime partition sum -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge

open MeasureTheory OccupationRefinement.NormalizedTrace

/-- The offset between the partition boundary and the split boundary is half a unit of inverse temperature. -/
def traceBoundary (μ : Law) := splitBoundary μ + 1/2

private theorem shift_power (u : ℝ) (hu : 0 < u) (b : ℝ) (n : ℕ+) :
    u ^ exponent n * boltzmann b n = boltzmann (b - Real.log u / energy 2) n := by
  rw [Real.rpow_def_of_pos hu,boltzmann,boltzmann,← Real.exp_add,exponent]
  congr 1
  ring

theorem norm_weight (μ : Law) (s : ℂ) (n : ℕ+) :
    ‖dampedHeat μ s n‖ = weight μ n * boltzmann s.re n := by
  rw [dampedHeat,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_mem μ n).1,norm_heat]
  rfl

/-- Above the upper edge, an ordinary shifted zeta series majorizes the partition sum. -/
theorem trace_above (μ : Law) (hr : 0 < edge μ) (s : ℂ) (h : traceBoundary μ < s.re) :
    traceDomain μ s := by
  have t : 1 < s.re - Real.log (edge μ)/energy 2 := by
    unfold traceBoundary splitBoundary at h; linarith only [h]
  apply ((summable_boltzmann_iff _).mpr t).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [norm_weight,← shift_power _ hr]
  exact mul_le_mul_of_nonneg_right (upper_moment μ (exponent_nonneg n)) (boltzmann_pos _ _).le

/-- Below the boundary a positive fraction of the gas dominates a constant multiple of the
harmonic series, regardless of how small that fraction is. -/
theorem trace_below (μ : Law) (hr : 0 < edge μ) (s : ℂ) (h : s.re < traceBoundary μ) :
    ¬ traceDomain μ s := by
  let u := scale (s.re-1)
  have hu : 0 < u := scale_pos _
  have hlog : Real.log u = (s.re-1)*energy 2 := Real.log_exp _
  have hlo : u < edge μ := by
    apply (Real.log_lt_log_iff hu hr).mp
    rw [hlog]
    apply (lt_div_iff₀ log_two_pos).mp
    unfold traceBoundary splitBoundary at h
    linarith only [h]
  have shift : s.re - Real.log u / energy 2 = 1 := by
    rw [hlog,mul_div_cancel_right₀ _ log_two_pos.ne']; ring
  have hm := tailMass_pos μ hlo
  intro dom
  have harmonic : Summable (fun n => tailMass μ u * boltzmann 1 n) := by
    apply dom.of_nonneg_of_le (fun n => mul_nonneg hm.le (boltzmann_pos _ _).le)
    intro n
    have eqn := shift_power u hu s.re n
    rw [shift] at eqn
    rw [norm_weight,← eqn,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lower_moment μ (exponent_nonneg n) hu.le)
      (boltzmann_pos _ _).le
  have bad := (summable_boltzmann_iff 1).mp ((summable_mul_left_iff hm.ne').mp harmonic)
  exact (lt_irrefl _) bad

#print axioms trace_above
#print axioms trace_below
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
