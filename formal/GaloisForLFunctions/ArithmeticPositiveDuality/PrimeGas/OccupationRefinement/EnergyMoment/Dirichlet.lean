import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Weights
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv

/-! # Energy carried by the ordinary Gibbs distribution -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment

open Filter NormalizedTrace
open scoped Topology

def energyWeight (b : TraceTemperature) (n : ℕ+) := energy n * boltzmann b.val n

theorem energyWeight_nonneg (b : TraceTemperature) (n : ℕ+) : 0 ≤ energyWeight b n :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast n.property)) (boltzmann_pos _ _).le

private theorem inside (b : TraceTemperature) :
    LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < ((b.val : ℂ).re : EReal) := by
  rw [LSeries.abscissaOfAbsConv_one,Complex.ofReal_re]
  exact_mod_cast b.property

private theorem log_term (b : TraceTemperature) (n : ℕ+) :
    LSeries.term (LSeries.logMul 1) (b.val : ℂ) n.val = (energyWeight b n : ℂ) := by
  have ht : (boltzmann b.val n : ℂ) = heat (b.val : ℂ) n := by
    simp only [boltzmann,heat,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  have he : Complex.log (n.val : ℂ) = (energy n : ℂ) := by
    exact Complex.natCast_log.symm
  rw [LSeries.term_of_ne_zero n.ne_zero,LSeries.logMul, Pi.one_apply,mul_one,he,
    energyWeight,Complex.ofReal_mul,ht,heat_eq_cpow,Complex.cpow_neg,div_eq_mul_inv]

/-- Absolute convergence holds throughout the full real partition domain. -/
theorem summable_energyWeight (b : TraceTemperature) : Summable (energyWeight b) := by
  have full : Summable (LSeries.term (LSeries.logMul 1) (b.val : ℂ)) :=
    LSeriesSummable_logMul_of_lt_re (inside b)
  have hs := full.comp_injective PNat.coe_injective
  exact (Complex.hasSum_re hs.hasSum).summable.congr fun n => congrArg Complex.re (log_term b n)

/-- The energy sum is the negative complex derivative of the partition function. -/
theorem zeta_derivative (b : TraceTemperature) :
    HasDerivAt riemannZeta (-((∑' n, energyWeight b n : ℝ) : ℂ)) (b.val : ℂ) := by
  have value : LSeries (LSeries.logMul 1) (b.val : ℂ) = ((∑' n, energyWeight b n : ℝ) : ℂ) := by
    rw [LSeries,← tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _),Complex.ofReal_tsum]
    exact tsum_congr (log_term b)
  rw [←value]
  apply (LSeries_hasDerivAt (inside b)).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_re.continuousAt.tendsto.eventually_const_lt
    (show (1:ℝ) < (b.val : ℂ).re from b.property)] with z hz
  exact (LSeries_one_eq_riemannZeta hz).symm

#print axioms summable_energyWeight
#print axioms zeta_derivative

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment
