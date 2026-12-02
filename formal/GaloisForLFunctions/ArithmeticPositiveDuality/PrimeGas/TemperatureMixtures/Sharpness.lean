import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Stability
import Mathlib.Probability.Distributions.Bernoulli

/-! # Sharp failure of a linear variance bound at the prime three -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

private def halfLevel : Level := ⟨1/2,by constructor <;> norm_num⟩

/-- Equal masses at the vacuum and a chosen prime-two attenuation. -/
def fair (u : Level) : Law := ⟨bernoulliMeasure vacuum u halfLevel,inferInstance⟩

private theorem fair_moment (u : Level) {a : ℝ} (ha : 0 < a) : moment (fair u) a = u.val^a/2 := by
  change (∫ r : Level, r.val^a ∂bernoulliMeasure vacuum u halfLevel) = _
  rw [integral_bernoulliMeasure]
  change (1/2:ℝ)*((0:ℝ)^a)+(1-1/2)*u.val^a = _
  rw [Real.zero_rpow ha.ne']
  ring

private theorem fair_average (u : Level) : average (fair u) = u.val/2 := by
  rw [←weight_two,weight,exponent_two,fair_moment u zero_lt_one,Real.rpow_one]

theorem fair_defect (u : Level) : defect (fair u) = u.val^2/4 := by
  rw [defect,weight_two,fair_average,weight,exponent_four,fair_moment u (by norm_num),Real.rpow_two]
  ring

private def coefficient := 1/2-(1/2:ℝ)^(exponent 3)

private theorem coeff_pos : 0 < coefficient := by
  apply sub_pos.mpr
  calc
    _ < (1/2:ℝ)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) exponent_three.1
    _ = _ := Real.rpow_one _

theorem fair_three (u : Level) :
    weight (fair u) 3-(average (fair u))^(exponent 3) = coefficient*u.val^(exponent 3) := by
  have ha := zero_lt_one.trans exponent_three.1
  rw [weight,fair_moment u ha,fair_average,div_eq_mul_inv u.val,Real.mul_rpow u.property.1 (by positivity)]
  unfold coefficient
  rw [one_div]
  ring

private def levelAt (j : ℕ) : Level := ⟨1/((j:ℝ)+1),by
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) j]⟩

/-- Every larger variance exponent fails, for arbitrarily small positive mixing defects. -/
theorem sharp_at_three (q : Ioi (exponent 3/2)) (C δ : Ioi (0:ℝ)) :
    ∃ μ : Law, 0 < defect μ ∧ defect μ < δ.val ∧
      C.val*(defect μ)^q.val < weight μ 3-(average μ)^(exponent 3) := by
  let a := exponent 3
  have qa : a/2 < q.val := q.property
  have e : 0 < 2*q.val-a := by linarith only [qa]
  have hq : 0 ≤ q.val := (half_pos (zero_lt_one.trans exponent_three.1)).le.trans qa.le
  have hlim : Tendsto (fun j => (levelAt j).val) atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim : Tendsto (fun j => C.val*(levelAt j).val^(2*q.val-a)) atTop (𝓝 0) := by
    have h := ((Real.continuous_rpow_const e.le).continuousAt.tendsto.comp hlim).const_mul C.val
    simpa only [Function.comp_def,Real.zero_rpow e.ne',mul_zero] using h
  obtain ⟨j,small,hδ⟩ := ((lim.eventually_lt_const coeff_pos).and (hlim.eventually_lt_const δ.property)).exists
  let u := levelAt j
  have hu : 0 < u.val := one_div_pos.mpr (by positivity)
  have vu : defect (fair u) ≤ u.val := by
    rw [fair_defect]
    have h := mul_le_of_le_one_right hu.le u.property.2
    nlinarith only [h,hu.le]
  have vpow : (defect (fair u))^q.val ≤ u.val^(2*q.val) := by
    rw [fair_defect,Real.rpow_mul hu.le,Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [sq_nonneg u.val]) hq
  refine ⟨fair u,by rw [fair_defect]; positivity,vu.trans_lt hδ,?_⟩
  rw [fair_three]
  calc
    _ ≤ C.val*u.val^(2*q.val) := mul_le_mul_of_nonneg_left vpow C.property.le
    _ = (C.val*u.val^(2*q.val-a))*u.val^a := by rw [mul_assoc,←Real.rpow_add hu]; congr 2; ring
    _ < _ := mul_lt_mul_of_pos_right small (Real.rpow_pos_of_pos hu a)

#print axioms fair_defect
#print axioms sharp_at_three

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures
