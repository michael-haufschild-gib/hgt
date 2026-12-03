import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange.Laws
import GaloisForLFunctions.HTGeometry.MonotoneLikelihoodRatio
import GaloisForLFunctions.RHTower.PolynomialFockPotentialGeometry

/-! # Two-sample bounds on the composition excess of real powers -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition

open MeasureTheory Filter

def excess (μ : Law) (a b : ℝ) := moment μ (a+b) - moment μ a * moment μ b

abbrev second (μ : Law) := moment μ 2

theorem first_eq (μ : Law) : moment μ 1 = average μ := by simp [moment, average]

theorem second_eq (μ : Law) : second μ = weight μ 4 := by rw [weight, exponent_four]

theorem variance_eq (μ : Law) : defect μ = second μ - (average μ)^2 := by
  rw [second_eq, defect, weight_two]

theorem moment_nonneg (μ : Law) (a : ℝ) : 0 ≤ moment μ a :=
  integral_nonneg fun r => Real.rpow_nonneg r.property.1 _

private theorem pow_add (x : Level) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x.val^(a+b) = x.val^a * x.val^b := Real.rpow_add_of_nonneg x.property.1 ha hb

private theorem pow_succ (x : Level) {a : ℝ} (ha : 0 ≤ a) :
    x.val^(1+a) = x.val * x.val^a := by rw [pow_add x zero_le_one ha, Real.rpow_one]

/-- Increasing powers remain positively correlated after weighting each draw by its attenuation. -/
theorem size_weighted (μ : Law) {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) :
    moment μ (1+c) * moment μ (1+k) ≤ moment μ (1+(c+k)) * average μ := by
  let f := fun x : Level => x.val*x.val^k
  let g := fun x : Level => x.val^c
  have hf : Continuous f := continuous_subtype_val.mul (continuous_power hk)
  have hg : Continuous g := continuous_power hc
  have pos (x y : Level) : 0 ≤ (g y-g x)*(x.val*f y-y.val*f x) := by
    have prod : 0 ≤ (g y-g x)*(y.val^k-x.val^k) := by
      rcases le_total x.val y.val with h | h
      · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow x.property.1 h hc))
          (sub_nonneg.mpr (Real.rpow_le_rpow x.property.1 h hk))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow y.property.1 h hc))
          (sub_nonpos.mpr (Real.rpow_le_rpow y.property.1 h hk))
    have scaled := mul_nonneg (mul_nonneg x.property.1 y.property.1) prod
    dsimp only [f]
    linarith only [scaled]
  have h := _root_.HTGeometry.integral_mul_integral_le_of_monotoneLikelihoodKernel
    (integrable_cont μ hf) (integrable_cont μ continuous_subtype_val)
    (integrable_cont μ (hg.mul hf)) (integrable_cont μ (hg.mul continuous_subtype_val))
    (Eventually.of_forall fun z => pos z.1 z.2)
  have eqn (x : Level) : g x*f x = x.val^(1+(c+k)) := by
    rw [pow_succ x (add_nonneg hc hk), pow_add x hc hk]; dsimp only [f,g]; ring
  have gh (x : Level) : g x*x.val = x.val^(1+c) := by rw [pow_succ x hc]; exact mul_comm _ _
  have ff (x : Level) : f x = x.val^(1+k) := (pow_succ x hk).symm
  simp only [eqn, gh] at h
  simpa only [ff, moment, average] using h

/-- The common denominator of the normalized moment inequalities is the second moment. -/
theorem product_bound (μ : Law) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    second μ * (moment μ a * moment μ b) ≤ (average μ)^2 * moment μ (a+b) := by
  have h₁ := size_weighted μ (sub_nonneg.mpr ha) zero_le_one
  have h₂ := size_weighted μ (sub_nonneg.mpr hb) (zero_le_one.trans ha)
  rw [show 1+(a-1)=a by ring, show (1:ℝ)+1=2 by norm_num, show 1+(a-1+1)=1+a by ring] at h₁
  rw [show 1+(b-1)=b by ring, show 1+(b-1+a)=a+b by ring] at h₂
  have p := mul_le_mul_of_nonneg_right h₁ (moment_nonneg μ b)
  have q := mul_le_mul_of_nonneg_right h₂ (average_mem μ).1
  change moment μ 2 * _ ≤ _
  linarith only [p,q]

private theorem power_step {a : ℝ} (ha : 1 ≤ a) (x y : Level) (h : x.val ≤ y.val) :
    y.val^a-x.val^a ≤ a*(y.val-x.val) := by
  rcases eq_or_lt_of_le h with he | hl
  · rw [he]; simp
  have hy := x.property.1.trans_lt hl
  have t := _root_.RHTower.rpow_tangent_lower hy x.property.1 ha
  have d := Real.rpow_le_one hy.le y.property.2 (sub_nonneg.mpr ha)
  have hcoef := mul_le_of_le_one_right (zero_le_one.trans ha) d
  have upper := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr h)
  linarith only [t,upper]

private def kernel (a b : ℝ) (z : Level × Level) :=
  (z.2.val^a-z.1.val^a)*(z.2.val^b-z.1.val^b)

private theorem kernel_integrable (μ : Law) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (kernel a b) ((μ : Measure Level).prod (μ : Measure Level)) := by
  have h t (ht : 0 ≤ t) := ((continuous_power ht).comp continuous_snd).sub
    ((continuous_power ht).comp continuous_fst)
  exact ((h a ha).mul (h b hb)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_kernel (μ : Law) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ z, kernel a b z ∂(μ : Measure Level).prod (μ : Measure Level) = 2 * excess μ a b := by
  have h := _root_.HTGeometry.integral_monotoneLikelihoodKernel_eq_two_mul_gap
    (integrable_cont μ (continuous_power hb)) (integrable_const (μ := (μ : Measure Level)) (1 : ℝ))
    (integrable_cont μ ((continuous_power ha).mul (continuous_power hb)))
    (integrable_cont μ ((continuous_power ha).mul continuous_const))
  simpa only [kernel, excess, moment, pow_add _ ha hb, one_mul, mul_one, integral_const,
    probReal_univ, one_smul] using h

/-- On the unit interval the largest possible slopes of the two powers are a and b. -/
theorem linear_upper (μ : Law) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    excess μ a b ≤ a*b*defect μ := by
  have ordered (x y : Level) (h : x.val ≤ y.val) :
      kernel a b (x,y) ≤ (a*b)*kernel 1 1 (x,y) := by
    have hh := mul_le_mul (power_step ha x y h) (power_step hb x y h)
      (sub_nonneg.mpr (Real.rpow_le_rpow x.property.1 h (zero_le_one.trans hb)))
      (mul_nonneg (zero_le_one.trans ha) (sub_nonneg.mpr h))
    simp only [kernel, Real.rpow_one]
    linarith only [hh]
  have flip (a b : ℝ) (x y : Level) : kernel a b (x,y) = kernel a b (y,x) := by unfold kernel; ring
  have h := integral_mono (kernel_integrable μ (zero_le_one.trans ha) (zero_le_one.trans hb))
    ((kernel_integrable μ zero_le_one zero_le_one).const_mul (a*b)) (fun z => by
      rcases le_total z.1.val z.2.val with h | h
      · exact ordered _ _ h
      · rw [show z = (z.1,z.2) from rfl, flip a b, flip 1 1]; exact ordered _ _ h)
  rw [integral_const_mul, mean_kernel μ (zero_le_one.trans ha) (zero_le_one.trans hb),
    mean_kernel μ zero_le_one zero_le_one] at h
  have v : excess μ 1 1 = defect μ := by rw [excess, first_eq, variance_eq]; norm_num [second,sq]
  rw [v] at h
  linarith only [h]

#print axioms product_bound
#print axioms linear_upper

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition
