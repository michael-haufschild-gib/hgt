import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Moments

/-! # Sharp lower bounds from the first two attenuation moments -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition

open MeasureTheory

/-- Mean attenuation after weighting each draw proportionally to its attenuation. -/
def pivot (μ : Law) := second μ / average μ

theorem second_le_mean (μ : Law) : second μ ≤ average μ := by
  rw [second_eq, ← weight_two]
  exact weight_antitone μ (by decide : (2 : ℕ+) ≤ 4)

theorem pivot_mul (μ : Law) (hm : 0 < average μ) : pivot μ * average μ = second μ :=
  div_mul_cancel₀ _ hm.ne'

theorem pivot_bounds (μ : Law) (hm : 0 < average μ) : average μ ≤ pivot μ ∧ pivot μ ≤ 1 := by
  constructor
  · apply (le_div_iff₀ hm).mpr
    have v := defect_nonneg μ
    rw [variance_eq, sq] at v
    exact sub_nonneg.mp v
  · exact (div_le_one₀ hm).mpr (second_le_mean μ)

/-- The tangent correction integrates to zero at the mean of the size-weighted draws. -/
theorem power_moment_lower (μ : Law) (hm : 0 < average μ) {d : ℝ} (hd : 2 ≤ d) :
    second μ * (pivot μ)^(d-2) ≤ moment μ d := by
  let u := pivot μ
  let c := (d-1)*u^(d-1-1)
  have hu : 0 < u := hm.trans_le (pivot_bounds μ hm).1
  have hc : 1 ≤ d-1 := by linarith only [hd]
  have splitpow (x : ℝ) (hx : 0 ≤ x) {e : ℝ} (he : 0 ≤ e) :
      x^(1+e) = x*x^e := by rw [Real.rpow_add_of_nonneg hx zero_le_one he, Real.rpow_one]
  have point (r : Level) :
      u^(d-1)*r.val + c*(r.val^2-u*r.val) ≤ r.val^d := by
    have h := mul_le_mul_of_nonneg_left (_root_.RHTower.rpow_tangent_lower hu r.property.1 hc) r.property.1
    calc
      _ ≤ r.val*r.val^(d-1) := by dsimp only [c]; linarith only [h]
      _ = _ := by
        rw [← splitpow _ r.property.1 (zero_le_one.trans hc), show 1+(d-1)=d by ring]
  have h := integral_mono (integrable_cont μ (by fun_prop)) (integrable_cont μ (continuous_power
    (show 0 ≤ d by linarith only [hd]))) point
  rw [integral_add (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)),
    integral_const_mul, integral_const_mul,
    integral_sub (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)),
    integral_const_mul, ← weight_four, ← second_eq] at h
  change u^(d-1)*average μ + c*(second μ-u*average μ) ≤ moment μ d at h
  rw [show u*average μ=second μ from pivot_mul μ hm, sub_self, mul_zero, add_zero] at h
  have power : u^(d-1) = u*u^(d-2) := by
    rw [show d-1=1+(d-2) by ring, splitpow _ hu.le (sub_nonneg.mpr hd)]
  rw [power] at h
  calc
    _ = u*u^(d-2)*average μ := by rw [← pivot_mul μ hm]; dsimp only [u]; ring
    _ ≤ _ := h

theorem positive_mean_lower (μ : Law) (hm : 0 < average μ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    defect μ * (pivot μ)^(a+b-2) ≤ excess μ a b := by
  have hp := product_bound μ ha hb
  have hM := mul_le_mul_of_nonneg_left
    (power_moment_lower μ hm (show 2 ≤ a+b by linarith only [ha,hb])) (defect_nonneg μ)
  have hs : 0 < second μ := (pivot_mul μ hm) ▸ mul_pos (hm.trans_le (pivot_bounds μ hm).1) hm
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [excess]
  rw [variance_eq] at hM ⊢
  linarith only [hM,hp]

theorem excess_single (r : Level) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    excess (single r) a b = 0 := by
  rw [excess, single_moment, single_moment, single_moment,
    Real.rpow_add_of_nonneg r.property.1 ha hb, sub_self]

theorem mean_zero_variance (μ : Law) (h : average μ = 0) : defect μ = 0 := by
  have hs := second_le_mean μ
  rw [h] at hs
  rw [variance_eq, h, le_antisymm hs (moment_nonneg μ 2)]
  ring

theorem sharp_lower (μ : Law) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    defect μ * (2*Real.sqrt (defect μ))^(a+b-2) ≤ excess μ a b := by
  rcases (average_mem μ).1.eq_or_lt with hz | hm
  · have zero := mean_zero_variance μ hz.symm
    rw [zero, zero_mul]
    rw [(defect_zero_iff μ).mp zero, excess_single _ (zero_le_one.trans ha) (zero_le_one.trans hb)]
  · have v := Real.sq_sqrt (defect_nonneg μ)
    have spread := sq_nonneg (average μ-Real.sqrt (defect μ))
    have le : 2*Real.sqrt (defect μ) ≤ pivot μ := by
      apply (le_div_iff₀ hm).mpr
      nlinarith only [v,spread,variance_eq μ]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) le
      (by linarith only [ha,hb] : 0 ≤ a+b-2)) (defect_nonneg μ)).trans (positive_mean_lower μ hm ha hb)

theorem zero_iff (μ : Law) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    excess μ a b = 0 ↔ μ = single (center μ) := by
  constructor
  · intro zero
    apply (defect_zero_iff μ).mp
    by_contra hn
    have hv := lt_of_le_of_ne (defect_nonneg μ) (Ne.symm hn)
    have pos := mul_pos hv (Real.rpow_pos_of_pos (mul_pos (by norm_num : (0:ℝ)<2)
      (Real.sqrt_pos.mpr hv)) (a+b-2))
    exact (pos.trans_le (sharp_lower μ ha hb)).ne' zero
  · intro h
    exact (congrArg (fun ν => excess ν a b) h).trans
      (excess_single (center μ) (zero_le_one.trans ha) (zero_le_one.trans hb))

#print axioms power_moment_lower
#print axioms sharp_lower
#print axioms zero_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition
