import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.Moments

/-! # The surviving fraction at the boundary of bounded splitting -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
open Filter Topology MeasureTheory

/-- Mass of preparations attaining the greatest attenuation factor present in the gas. -/
def atom (μ : Law) := (μ : Measure Level).real {r | r.val = edge μ}

theorem atom_nonneg (μ : Law) : 0 ≤ atom μ := ENNReal.toReal_nonneg

theorem vanishing_power {b : ℝ} (hb : 0 ≤ b) (hlt : b < 1) :
    Tendsto (fun n : ℕ+ => b ^ exponent n) atTop (𝓝 0) := by
  rcases hb.eq_or_lt with hz | hp
  · subst b
    apply tendsto_const_nhds.congr'
    filter_upwards [exponent_atTop.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    exact (Real.zero_rpow hn.ne').symm
  · simp only [Real.rpow_def_of_pos hp]
    exact Real.tendsto_exp_atBot.comp (exponent_atTop.const_mul_atTop_of_neg (Real.log_neg hp hlt))

theorem gain_integral (μ : Law) (s : ℂ) (n : ℕ+) :
    gain μ s n = ∫ r : Level, (r.val * scale (1/2-s.re)) ^ exponent n ∂(μ : Measure Level) := by
  rw [gain_eq,weight,moment,← integral_mul_const]
  exact integral_congr_ae (.of_forall fun r =>
    (Real.mul_rpow r.property.1 (scale_pos _).le).symm)

/-- In the interior all high-energy gain disappears. -/
theorem interior_limit (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) < 1) :
    Tendsto (gain μ s) atTop (𝓝 0) :=
  squeeze_zero (gain_nonnegative μ s) (gain_upper μ s)
    (vanishing_power (mul_nonneg (edge_mem μ).1 (scale_pos _).le) h)

/-- At the boundary, the gain of high inputs converges to the probability of drawing the upper edge. -/
theorem boundary_limit (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) = 1) :
    Tendsto (gain μ s) atTop (𝓝 (atom μ)) := by
  classical
  let b := scale (1/2-s.re)
  have hb : 0 < b := scale_pos _
  let S : Set Level := {r | r.val = edge μ}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_subtype_coe measurable_const
  let F := fun (n : ℕ+) (r : Level) => (r.val*b)^exponent n
  have meas (n : ℕ+) : Continuous (F n) :=
    (Real.continuous_rpow_const (exponent_nonneg n)).comp (continuous_subtype_val.mul continuous_const)
  have lim := tendsto_integral_filter_of_dominated_convergence
    (μ := (μ : Measure Level)) (l := (atTop : Filter ℕ+)) (F := F)
    (f := S.indicator (1 : Level → ℝ)) (fun _ => (1:ℝ))
    (.of_forall fun n => (meas n).aestronglyMeasurable) (by
      apply Eventually.of_forall
      intro n
      filter_upwards [ae_le_edge μ] with r hr
      have hn := mul_nonneg r.property.1 hb.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
      exact Real.rpow_le_one hn ((mul_le_mul_of_nonneg_right hr hb.le).trans h.le) (exponent_nonneg n))
    (integrable_const _) (by
      filter_upwards [ae_le_edge μ] with r hr
      by_cases eqr : r ∈ S
      · rw [Set.indicator_of_mem eqr,Pi.one_apply]
        have eqv : r.val*b = 1 := (congrArg (· * b) (show r.val = edge μ from eqr)).trans h
        simpa only [F,eqv,Real.one_rpow] using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ+)))
      · rw [Set.indicator_of_notMem eqr]
        exact vanishing_power (mul_nonneg r.property.1 hb.le)
          ((mul_lt_mul_of_pos_right (lt_of_le_of_ne hr eqr) hb).trans_eq h))
  rw [integral_indicator_one hS] at lim
  exact lim.congr fun n => (gain_integral μ s n).symm

theorem boundary_probability (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) = 1) :
    Tendsto (outputMass μ s) atTop (𝓝 (atom μ ^ 2)) := by
  exact ((boundary_limit μ s h).pow 2).congr fun n => (outputMass_eq μ s n).symm

#print axioms interior_limit
#print axioms boundary_limit
#print axioms boundary_probability
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
