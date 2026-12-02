import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.Clock
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The inverse of the one-prime log-odds clock preserves null sets -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes

open ModeCapacities PacketCalibration MeasureTheory Set

/-- Physical time as a function of one prime's log emission odds. -/
def inverseTime (p : Nat.Primes) (e : ℝ) : ℝ :=
  Real.log (1 + Real.exp e) / Real.log (p.val : ℝ)

private theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log (p.val : ℝ) :=
  Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)

def atEnergy (p : Nat.Primes) (e : ℝ) : Duration :=
  ⟨inverseTime p e, div_pos (Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos e))) (log_prime_pos p)⟩

theorem inverse_logOdds (p : Nat.Primes) (t : Duration) : inverseTime p (logOdds p t) = t.val := by
  have balance : 1 + Real.exp (logOdds p t) = Real.exp (t.val * Real.log (p.val : ℝ)) := by
    apply inv_injective
    simpa only [PacketCalibration.probability, one_div, survive, neg_mul, Real.exp_neg] using ordinary_reading p t
  rw [inverseTime, balance, Real.log_exp, mul_div_cancel_right₀ _ (log_prime_pos p).ne']

theorem logOdds_atEnergy (p : Nat.Primes) (e : ℝ) : logOdds p (atEnergy p e) = e := by
  obtain ⟨t, rfl⟩ := clock_onto p e
  exact congrArg (logOdds p) (Subtype.ext (inverse_logOdds p t))

theorem inverseTime_strict (p : Nat.Primes) : StrictMono (inverseTime p) := by
  intro x y h
  exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr h) 1)) (log_prime_pos p)

theorem differentiable_inverseTime (p : Nat.Primes) : Differentiable ℝ (inverseTime p) := by
  intro x
  exact (((Real.differentiableAt_exp (x := x)).const_add 1).log (by positivity)).div_const _

/-- The one-variable change-of-variables formula sends a measurable null set
to a null set under an injective differentiable map. -/
theorem null_image {f : ℝ → ℝ} (df : Differentiable ℝ f) (inj : Function.Injective f)
    {E : Set ℝ} (meas : MeasurableSet E) (null : volume E = 0) : volume (f '' E) = 0 := by
  have eqn := lintegral_image_eq_lintegral_abs_deriv_mul meas
    (fun x _ => (df x).hasDerivAt.hasDerivWithinAt) inj.injOn (fun _ => 1)
  simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul,
    Measure.restrict_eq_zero.mpr null, lintegral_zero_measure] using eqn

theorem clock_image (p : Nat.Primes) (K : Set ℝ) :
    logOdds p '' {t : Duration | t.val ∈ K} = inverseTime p ⁻¹' K := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_preimage, inverse_logOdds]
    exact ht
  · intro hx
    exact ⟨atEnergy p x, hx, logOdds_atEnergy p x⟩

#print axioms inverse_logOdds
#print axioms null_image
#print axioms clock_image

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes
