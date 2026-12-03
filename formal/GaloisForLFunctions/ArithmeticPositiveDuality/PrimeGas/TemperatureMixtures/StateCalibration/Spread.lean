import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration.Reading

/-! # Sharp relative dispersion from two real power moments -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration

open MeasureTheory PairComposition

/-- Difference of the log weights after removing any common exponential rescaling. -/
def gap (μ : Law) (a b : ℝ) := Real.log (moment μ b)-(b/a)*Real.log (moment μ a)

/-- Logarithm of the second moment divided by the squared first moment. -/
def spread (μ : Law) := Real.log (second μ)-2*Real.log (average μ)

private theorem chord (μ : Law) (hm : 0 < average μ) {b t : ℝ} (hb : 1 < b) (ht : 1 ≤ t) (htb : t ≤ b) :
    Real.log (moment μ t) ≤ Real.log (average μ) +
      (t-1)/(b-1)*(Real.log (moment μ b)-Real.log (average μ)) := by
  let v := (t-1)/(b-1)
  let w := 1-v
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr hb).le
  have hw : 0 ≤ w := sub_nonneg.mpr ((div_le_one₀ (sub_pos.mpr hb)).mpr (sub_le_sub_right htb 1))
  have sum : w+v=1 := sub_add_cancel _ _
  have power : w+b*v=t := by dsimp only [w,v]; field_simp [(sub_pos.mpr hb).ne']; ring
  let m := average μ
  let B := moment μ b
  have hB : 0 < B := positive_moment μ hm hb.le
  let D := m^w*B^v
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hm _) (Real.rpow_pos_of_pos hB _)
  have point (r : Level) : r.val^t/D ≤ (w/m)*r.val+(v/B)*r.val^b := by
    have h := Real.geom_mean_le_arith_mean2_weighted hw hv (div_nonneg r.property.1 hm.le)
      (div_nonneg (Real.rpow_nonneg r.property.1 b) hB.le) sum
    rw [Real.div_rpow r.property.1 hm.le, Real.div_rpow (Real.rpow_nonneg r.property.1 b) hB.le,
      ← Real.rpow_mul r.property.1, div_mul_div_comm, ← Real.rpow_add_of_nonneg r.property.1 hw
        (mul_nonneg (zero_le_one.trans hb.le) hv),power] at h
    dsimp only [D]
    calc
      _ ≤ w*(r.val/m)+v*(r.val^b/B) := h
      _ = _ := by ring
  have int := integral_mono (integrable_cont μ ((continuous_power (zero_le_one.trans ht)).div_const D))
    (integrable_cont μ ((continuous_const.mul continuous_subtype_val).add
      (continuous_const.mul (continuous_power (zero_le_one.trans hb.le))))) point
  change (∫ r : Level, r.val^t/D ∂(μ : Measure Level)) ≤
    ∫ r : Level, (w/m)*r.val+(v/B)*r.val^b ∂(μ : Measure Level) at int
  rw [integral_div, integral_add (integrable_cont μ (f := fun r => (w/m)*r.val) (by fun_prop))
      (integrable_cont μ (f := fun r => (v/B)*r.val^b) (continuous_const.mul (continuous_power (zero_le_one.trans hb.le)))),
    integral_const_mul,integral_const_mul] at int
  change moment μ t/D ≤ w/m*m+v/B*B at int
  rw [div_mul_cancel₀ _ hm.ne',div_mul_cancel₀ _ hB.ne',sum] at int
  have hh := Real.log_le_log (positive_moment μ hm ht) ((div_le_one₀ hD).mp int)
  rw [show D = m^w*B^v from rfl, Real.log_mul (Real.rpow_pos_of_pos hm _).ne'
    (Real.rpow_pos_of_pos hB _).ne',Real.log_rpow hm,Real.log_rpow hB] at hh
  change _ ≤ Real.log m + v*(Real.log B-Real.log m)
  dsimp only [w] at hh
  linarith only [hh]

/-- Above exponent two the two chord inequalities use up exactly one copy of the last log moment. -/
theorem relative_bound (μ : Law) (hm : 0 < average μ) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hb : 2 ≤ b) : (b/a-1)*spread μ ≤ gap μ a b := by
  have a0 := zero_lt_one.trans_le ha
  have b1 := ha.trans_lt hab
  have q1 : 0 ≤ b/a-1 := sub_nonneg.mpr ((one_le_div a0).mpr hab.le)
  let L := Real.log (moment μ b)-Real.log (average μ)
  have h1 := mul_le_mul_of_nonneg_left (chord μ hm b1 ha hab.le) (div_nonneg (zero_lt_one.trans b1).le a0.le)
  have h2 := mul_le_mul_of_nonneg_left (chord μ hm b1 (by norm_num : (1:ℝ) ≤ 2) hb) q1
  change _ ≤ (b/a)*(Real.log (average μ)+(a-1)/(b-1)*L) at h1
  change _ ≤ (b/a-1)*(Real.log (average μ)+(2-1)/(b-1)*L) at h2
  have weights : b/a*((a-1)/(b-1))+(b/a-1)*((2-1)/(b-1))=1 := by
    field_simp [a0.ne',(sub_pos.mpr b1).ne']; ring
  have eqn := congrArg (fun c : ℝ => c*L) weights
  simp only [one_mul] at eqn
  dsimp only [gap,spread,second,L] at *
  linarith only [h1,h2,eqn]

theorem spread_eq (μ : Law) (hm : 0 < average μ) :
    spread μ = Real.log (1+defect μ/(average μ)^2) := by
  have hs : 0 < second μ := (pivot_mul μ hm) ▸ mul_pos (hm.trans_le (pivot_bounds μ hm).1) hm
  have h : 1+defect μ/(average μ)^2 = second μ/(average μ)^2 := by
    rw [variance_eq]; field_simp [hm.ne']; ring
  rw [h, Real.log_div hs.ne' (pow_ne_zero _ hm.ne'),Real.log_pow,spread]; norm_num

theorem spread_pos (μ : Law) (hm : 0 < average μ) (hv : 0 < defect μ) : 0 < spread μ := by
  rw [spread_eq μ hm]
  exact Real.log_pos (lt_add_of_pos_right _ (div_pos hv (sq_pos_of_pos hm)))

/-- Reading errors enter with their exact exponent ratio, even if neither input is perfectly calibrated. -/
theorem log_mass_gap (μ : Law) (hm : 0 < average μ) (s : ℂ) (i j : Excited) :
    Real.log (outputMass μ s j.val) - exponent j.val/exponent i.val*Real.log (outputMass μ s i.val) =
      2*gap μ (exponent i.val) (exponent j.val) := by
  rw [mass_exp μ hm, mass_exp μ hm,Real.log_exp, Real.log_exp]
  unfold line weight gap exponent
  field_simp [(energy_pos i).ne',(energy_pos j).ne',log_two_pos.ne']
  ring

#print axioms relative_bound
#print axioms log_mass_gap

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration
