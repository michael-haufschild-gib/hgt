import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration.Spread

/-! # Absolute variance below the second moment -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration

open Set MeasureTheory PairComposition

/-- The least curvature of the power on the unit interval occurs at one. -/
private theorem curvature {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun x : ℝ => x^b-b*(b-1)/2*x^2) := by
  let k := b*(b-1)/2
  let f := fun x : ℝ => x^b-k*x^2
  let g := fun x : ℝ => b*x^(b-1)-k*(2*x)
  have first (x : ℝ) : HasDerivAt f (g x) x := by
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := b) (Or.inr hb)).sub
      ((hasDerivAt_pow 2 x).const_mul k)
    simpa only [f,g,Pi.sub_def,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] using h
  have dg : deriv f = g := funext fun x => (first x).deriv
  have second (x : ℝ) (hx : 0 < x) :
      HasDerivAt g (b*((b-1)*x^(b-1-1))-k*2) x := by
    have h := ((Real.hasDerivAt_rpow_const (x := x) (p := b-1) (Or.inl hx.ne')).const_mul b).sub
      (((hasDerivAt_id x).const_mul 2).const_mul k)
    simpa only [g,Pi.sub_def,id_eq,mul_one] using h
  change ConvexOn ℝ _ f
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) (fun x _ => (first x).continuousAt.continuousWithinAt)
    (fun x _ => (first x).differentiableAt.differentiableWithinAt)
  · rw [dg,interior_Icc]
    exact fun x hx => (second x hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    change 0 ≤ deriv (deriv f) x
    rw [dg,(second x hx.1).deriv]
    have low := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith only [hb'] : b-1-1 ≤ 0)
    rw [Real.rpow_zero] at low
    have mul := mul_le_mul_of_nonneg_left low (mul_nonneg (zero_le_one.trans hb) (sub_nonneg.mpr hb))
    dsimp only [k]; linarith only [mul]

theorem small_bound (μ : Law) {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) :
    b*(b-1)/2*defect μ ≤ moment μ b-(average μ)^b := by
  let k := b*(b-1)/2
  have cont : Continuous (fun x : ℝ => x^b-k*x^2) :=
    (Real.continuous_rpow_const (zero_le_one.trans hb)).sub (continuous_const.mul (continuous_id.pow 2))
  have h := (curvature hb hb').map_integral_le (μ := (μ : Measure Level)) (f := fun r : Level => r.val)
    cont.continuousOn isClosed_Icc (Filter.Eventually.of_forall fun r => r.property)
    (integrable_cont μ continuous_subtype_val) (integrable_cont μ (cont.comp continuous_subtype_val))
  change (average μ)^b-k*(average μ)^2 ≤ ∫ r : Level, r.val^b-k*r.val^2 ∂(μ : Measure Level) at h
  rw [integral_sub (integrable_cont μ (continuous_power (zero_le_one.trans hb)))
    (integrable_cont μ (by fun_prop)),integral_const_mul,← weight_four,← second_eq] at h
  change _ ≤ moment μ b-k*second μ at h
  rw [variance_eq]; dsimp only [k] at h; linarith only [h]

theorem small_gap_pos (μ : Law) (hm : 0 < average μ) (hv : 0 < defect μ) {b : ℝ}
    (hb : 1 < b) (hb' : b ≤ 2) : 0 < gap μ 1 b := by
  have pos := (mul_pos (half_pos (mul_pos (zero_lt_one.trans hb) (sub_pos.mpr hb))) hv).trans_le
    (small_bound μ hb.le hb')
  have h := Real.log_lt_log (Real.rpow_pos_of_pos hm b) (sub_pos.mp pos)
  rw [Real.log_rpow hm] at h
  simpa only [gap,first_eq,div_one,sub_pos] using h

#print axioms small_bound
#print axioms small_gap_pos

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration
