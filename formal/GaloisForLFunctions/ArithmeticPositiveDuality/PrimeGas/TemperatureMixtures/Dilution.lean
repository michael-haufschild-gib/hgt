import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Interference
import Mathlib.Probability.Distributions.Bernoulli

/-! # Vacuum admixture turns an interference zero into a measurement of the vacuum fraction -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures

open MeasureTheory ProbabilityTheory

/-- Thermal populations with a vacuum fraction d and a remaining prime-two attenuation r. -/
def diluted (d r : Level) : Law := ⟨bernoulliMeasure vacuum r d,inferInstance⟩

theorem diluted_weight (d r : Level) (n : ℕ+) :
    weight (diluted d r) n = d.val*weight (single vacuum) n + (1-d.val)*weight (single r) n := by
  change (∫ x : Level, x.val^(exponent n) ∂bernoulliMeasure vacuum r d) = _
  rw [integral_bernoulliMeasure,weight,weight,single_moment,single_moment]
  rfl

/-- A common vacuum draw induces a correlation of d(1−d)r² between two prime-two amplitudes. -/
theorem diluted_defect (d r : Level) : defect (diluted d r) = d.val*(1-d.val)*r.val^2 := by
  rw [defect,diluted_weight,diluted_weight,vacuum_weight,vacuum_weight]
  simp only [weight,exponent_four,exponent_two,single_moment,Real.rpow_one,Real.rpow_two]
  norm_num
  ring

private theorem diluted_heat (d r : Level) (s : ℂ) (n : ℕ+) : dampedHeat (diluted d r) s n =
    (d.val:ℂ)*dampedHeat (single vacuum) s n + (1-(d.val:ℂ))*dampedHeat (single r) s n := by
  simp only [dampedHeat,diluted_weight,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
  ring

private theorem diluted_difference (d r : Level) (s : ℂ) (k : ℕ) : difference (diluted d r) s k =
    (d.val:ℂ)*difference (single vacuum) s k + (1-(d.val:ℂ))*difference (single r) s k := by
  simp only [difference,diluted_heat]
  ring

/-- The diluted trace exists as far left as the paired trace of the finite-temperature component. -/
theorem diluted_trace (d r : Level) (s : ℂ) (h : pairedDomain (single r) s) :
    ∃ hd : pairedDomain (diluted d r) s,
      ContinuousLinearMap.opTrace (pairedOperator (diluted d r) s hd) =
        (d.val:ℂ) + (1-(d.val:ℂ))*ContinuousLinearMap.opTrace (pairedOperator (single r) s h) := by
  obtain ⟨hv,unit⟩ := vacuum_interference s
  rw [pairedOperator,diagonal_trace] at unit
  have vacuum_sum : HasSum (difference (single vacuum) s) 1 :=
    unit ▸ hv.of_norm.hasSum
  have total := (vacuum_sum.mul_left (d.val:ℂ)).add (h.of_norm.hasSum.mul_left (1-(d.val:ℂ)))
  have sums := total.congr_fun (diluted_difference d r s)
  refine ⟨sums.summable.norm,?_⟩
  rw [pairedOperator,pairedOperator,diagonal_trace,diagonal_trace,sums.tsum_eq,mul_one]

/-- Throughout the translated critical strip the trace at every original zero is the same vacuum fraction. -/
theorem at_shifted_zero (d r : Level) (hr : 0<r.val) (s : ℂ)
    (hs : 0<(s+(temperature r:ℂ)).re ∧ (s+(temperature r:ℂ)).re<1)
    (hz : riemannZeta (s+(temperature r:ℂ))=0) :
    ∃ hd : pairedDomain (diluted d r) s,
      ContinuousLinearMap.opTrace (pairedOperator (diluted d r) s hd) = (d.val:ℂ) := by
  obtain ⟨hd,h⟩ := diluted_trace d r s (shifted_paired_domain r hr s hs.1)
  exact ⟨hd,by simpa only [(shifted_zeros r hr s hs).mpr hz,mul_zero,add_zero] using h⟩

/-- The ordinary unshifted gas under vacuum dilution has unit vacuum weight
and the same attenuation on every excited label. -/
theorem unshifted_weight (d : Level) (n : ℕ+) :
    weight (diluted d 1) n = if n=1 then 1 else 1-d.val := by
  rw [diluted_weight,vacuum_weight,weight,single_moment]
  change _ + (1-d.val)*(1:ℝ)^(exponent n) = _
  rw [Real.one_rpow,mul_one]
  split <;> ring

theorem at_zeta_zero (d : Level) (s : OpenStrip) (hz : riemannZeta s.val=0) :
    ∃ hd : pairedDomain (diluted d 1) s.val,
      ContinuousLinearMap.opTrace (pairedOperator (diluted d 1) s.val hd) = (d.val:ℂ) := by
  have temp : temperature (1:Level)=0 := by change -Real.log 1 / energy 2 = 0; simp
  have shift : s.val+(temperature (1:Level):ℂ)=s.val := by rw [temp,Complex.ofReal_zero,add_zero]
  exact at_shifted_zero d 1 (show (0:ℝ)<1 from zero_lt_one) s.val (shift.symm ▸ s.property) (shift.symm ▸ hz)

#print axioms diluted_defect
#print axioms diluted_trace
#print axioms unshifted_weight
#print axioms at_zeta_zero

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures
