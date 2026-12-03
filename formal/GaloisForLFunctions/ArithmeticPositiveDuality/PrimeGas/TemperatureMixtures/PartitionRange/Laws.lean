import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Stability
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Partition
import GaloisForLFunctions.HTGeometry.ProbabilityMeasureSimplex

/-! # Extremal attenuation laws at fixed mean -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange

open MeasureTheory
open scoped ENNReal

/-- Choose the first preparation with probability t. -/
def blend (t : Level) (μ ν : Law) : Law :=
  HTGeometry.probabilityMixture (ENNReal.ofReal t.val)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal t.property.2) μ ν

theorem integral_blend (t : Level) (μ ν : Law) {f : Level → ℝ} (hf : Continuous f) :
    ∫ r, f r ∂(blend t μ ν : Measure Level) =
      t.val * (∫ r, f r ∂(μ : Measure Level)) + (1-t.val) * (∫ r, f r ∂(ν : Measure Level)) := by
  have ht : ENNReal.ofReal t.val ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal t.property.2
  rw [blend, HTGeometry.probabilityMixture_toMeasure, integral_add_measure]
  · rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_sub_of_le ht ENNReal.one_ne_top]
    simp only [ENNReal.toReal_ofReal t.property.1, ENNReal.toReal_one, smul_eq_mul]
  · exact (integrable_cont μ hf).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_cont ν hf).smul_measure ((tsub_le_self : 1-ENNReal.ofReal t.val ≤ 1).trans_lt
      ENNReal.one_lt_top).ne

theorem average_blend (t : Level) (μ ν : Law) :
    average (blend t μ ν) = t.val * average μ + (1-t.val) * average ν :=
  integral_blend t μ ν continuous_subtype_val

theorem weight_blend (t : Level) (μ ν : Law) (n : ℕ+) :
    weight (blend t μ ν) n = t.val * weight μ n + (1-t.val) * weight ν n :=
  integral_blend t μ ν (continuous_power (exponent_nonneg n))

/-- Full transmission with probability m, vacuum otherwise. -/
def endpoints (m : Level) := blend m (single 1) (single vacuum)

theorem average_endpoints (m : Level) : average (endpoints m) = m.val := by
  rw [endpoints, average_blend, single_average, single_average]
  change _ * 1 + _ * 0 = _
  ring

theorem weight_one (μ : Law) : weight μ 1 = 1 := by
  simp [weight, moment, exponent_one]

theorem weight_clear (n : ℕ+) : weight (single 1) n = 1 := by
  rw [weight, single_moment]; exact Real.one_rpow _

theorem weight_endpoints (m : Level) (n : ℕ+) (hn : n ≠ 1) : weight (endpoints m) n = m.val := by
  rw [endpoints, weight_blend, weight_clear, vacuum_weight, if_neg hn]
  ring

private theorem two_le {n : ℕ+} (hn : n ≠ 1) : (2 : ℕ+) ≤ n := by
  change 2 ≤ n.val
  have h : n.val ≠ 1 := fun h => hn (Subtype.ext h)
  have := n.pos
  omega

/-- Every excited state lies between the pure preparation and the endpoint mixture. -/
theorem weight_bounds (μ : Law) (n : ℕ+) :
    weight (single (center μ)) n ≤ weight μ n ∧ weight μ n ≤ weight (endpoints (center μ)) n := by
  by_cases hn : n = 1
  · simp [hn, weight_one]
  have order := two_le hn
  constructor
  · rw [weight, single_moment]
    apply jensen_lower
    exact exponent_two ▸ exponent_mono.monotone order
  · rw [weight_endpoints _ _ hn]
    exact (weight_antitone μ order).trans_eq (weight_two μ)

/-- The fourth-state upper gap is zero precisely for an endpoint mixture. -/
theorem upper_four_eq (μ : Law) :
    weight μ 4 = average μ ↔ μ = endpoints (center μ) := by
  constructor
  · intro same
    have hi := integrable_cont μ (f := fun r => r.val-r.val^2) (by fun_prop)
    have hzero : ∫ r : Level, r.val-r.val^2 ∂(μ : Measure Level) = 0 := by
      rw [integral_sub (integrable_cont μ continuous_subtype_val) (integrable_cont μ (by fun_prop)),
        ← weight_four, same]
      exact sub_self _
    have pos (r : Level) : 0 ≤ r.val-r.val^2 := by
      rw [sq]; exact sub_nonneg.mpr (mul_le_of_le_one_right r.property.1 r.property.2)
    have support := (integral_eq_zero_iff_of_nonneg pos hi).mp hzero
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have chord : (fun r : Level => f r) =ᵐ[(μ : Measure Level)]
        fun r => r.val * f 1 + (1-r.val) * f vacuum := by
      filter_upwards [support] with r h
      change r.val-r.val^2=0 at h
      have hp : r.val * (1-r.val)=0 := by linarith only [h]
      rcases mul_eq_zero.mp hp with hz | ho
      · have hr : r = vacuum := Subtype.ext hz
        rw [hr]; change f vacuum = 0 * _ + (1-0)*_; ring
      · have hr : r = 1 := Subtype.ext (by linarith only [ho] : r.val = 1)
        rw [hr]; change f 1 = 1 * _ + (1-1)*_; ring
    rw [endpoints, integral_blend _ _ _ f.continuous, integral_congr_ae chord,
      integral_add (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)),
      integral_mul_const, integral_mul_const,
      integral_sub (integrable_const _) (integrable_cont μ continuous_subtype_val)]
    change _ = (center μ).val * (∫ r, f r ∂Measure.dirac (1 : Level)) +
      (1-(center μ).val)*(∫ r, f r ∂Measure.dirac vacuum)
    simp only [integral_dirac, integral_const, probReal_univ, one_smul]
    rfl
  · intro he
    exact (congrArg (fun ν => weight ν 4) he).trans (weight_endpoints _ _ (by decide))

#print axioms weight_bounds
#print axioms upper_four_eq

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange
