import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.PowerFamily
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Sharp summation threshold for outgoing Born probabilities -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
open MeasureTheory Set

private def unitShape : Shape := ⟨1,show (0:ℝ)<1 from zero_lt_one⟩

/-- Uniform attenuation on the prime-two coordinate. -/
def uniformGas : Law := family unitShape

private theorem uniform_measure : (uniformGas : Measure Level) = volume := by
  change volume.map (draw unitShape) = volume
  have reflection : draw unitShape = unitInterval.symm := by
    funext t
    apply Subtype.ext
    exact congrArg (fun x : ℝ => 1-x) (Real.rpow_one t.val)
  rw [reflection,unitInterval.measurePreserving_symm.map_eq]

theorem uniform_edge : edge uniformGas=1 := family_edge unitShape

/-- Averaging the attenuation over the full interval gives the reciprocal of one plus log-base-two energy. -/
theorem uniform_reading (n : ℕ+) : reading uniformGas n = (1+exponent n)⁻¹ := by
  have hr : 0 < edge uniformGas := by rw [uniform_edge]; exact zero_lt_one
  rw [reading_integral uniformGas hr,uniform_measure]
  simp only [ratio,uniform_edge,div_one]
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun x : ℝ => x ^ exponent n),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by linarith only [exponent_nonneg n]))]
  rw [Real.one_rpow,Real.zero_rpow (by linarith only [exponent_nonneg n] : exponent n+1 ≠ 0),
    sub_zero,one_div,add_comm (exponent n)]

theorem exponent_power (p : ℕ+) (k : ℕ) : exponent (p^k) = (k:ℝ)*exponent p := by
  induction k with
  | zero => simp only [pow_zero,exponent_one,Nat.cast_zero,zero_mul]
  | succ k ih => rw [pow_succ,exponent_mul,ih,Nat.cast_succ,add_mul,one_mul]

/-- Squared norm on each input, including arbitrary phase along the critical line. -/
theorem uniform_mass (s : ℂ) (hs : s.re=1/2) (p : ℕ+) (k : ℕ) :
    outputMass uniformGas s (p^k) = ((1+(k:ℝ)*exponent p)⁻¹)^2 := by
  have line : splitBoundary uniformGas=1/2 := by
    rw [splitBoundary,uniform_edge,Real.log_one,zero_div,add_zero]
  have same : gain uniformGas s (p^k)=reading uniformGas (p^k) := by
    simp only [reading,gain_eq,Complex.ofReal_re,line,hs]
  rw [outputMass_eq,same,uniform_reading,exponent_power]

/-- For every excited state, summability of powers of its outgoing probabilities changes
exactly at one half. -/
theorem born_threshold (s : ℂ) (hs : s.re=1/2) (p : ℕ+) (hp : 2 ≤ p) (t : ℝ) :
    (Summable fun k : ℕ => (outputMass uniformGas s (p^k))^t) ↔ 1/2<t := by
  let A := exponent p
  have ha : 0 < A := by
    have le := exponent_mono.monotone hp
    rw [exponent_two] at le
    exact zero_lt_one.trans_le le
  have cpos := Real.rpow_pos_of_pos ha (2*t)
  have term (k : ℕ) : (outputMass uniformGas s (p^k))^t =
      (A^(2*t))⁻¹ * (1 / |(k:ℝ)+A⁻¹|^(2*t)) := by
    have hk : 0 < (k:ℝ)+A⁻¹ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (inv_pos.mpr ha)
    have shift : 1+(k:ℝ)*A = A*((k:ℝ)+A⁻¹) := by
      rw [mul_add,mul_inv_cancel₀ ha.ne']; ring
    rw [uniform_mass s hs]
    change (((1+(k:ℝ)*A)⁻¹)^2)^t = _
    rw [shift,← Real.rpow_two,← Real.rpow_mul (inv_pos.mpr (mul_pos ha hk)).le,
      Real.inv_rpow (mul_pos ha hk).le,Real.mul_rpow ha.le hk.le,abs_of_pos hk,one_div,mul_inv_rev]
    ring
  rw [summable_congr term,summable_mul_left_iff (inv_ne_zero cpos.ne'),Real.summable_one_div_nat_add_rpow]
  constructor <;> intro h <;> linarith only [h]

/-- At inverse temperature one the uniform gas has divergent trace, even though the actual
outgoing probabilities are summable along the powers of every excited state. -/
theorem probability_sum_counterexample :
    ¬traceDomain uniformGas 1 ∧ ∀ p : ℕ+, 2 ≤ p →
      Summable (fun k : ℕ => outputMass uniformGas ((1/2:ℝ):ℂ) (p^k)) := by
  have line : (1:ℂ).re = traceBoundary uniformGas := by
    rw [traceBoundary,splitBoundary,uniform_edge,Real.log_one,zero_div,add_zero]
    norm_num
  constructor
  · intro dom
    exact (lt_irrefl (1:ℝ)) ((family_domain unitShape 1 line).mp dom)
  · intro p hp
    have h := (born_threshold ((1/2:ℝ):ℂ) rfl p hp 1).mpr (by norm_num)
    simpa only [Real.rpow_one] using h

#print axioms uniform_reading
#print axioms born_threshold
#print axioms probability_sum_counterexample
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
