import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography.Spectrum
import GaloisForLFunctions.HTGeometry.LocalExponentialTestClosure

/-! # The discrete Gibbs measure on logarithmic energies -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout

open MeasureTheory Set NormalizedTrace EnergyTomography

/-- Atom at energy log n with its unnormalized thermal weight. -/
def spectralMeasure (b : TraceTemperature) : Measure ℝ :=
  Measure.sum fun n : ℕ+ => ENNReal.ofReal (boltzmann b.val n) • Measure.dirac (energy n)

instance (b : TraceTemperature) : IsFiniteMeasure (spectralMeasure b) := by
  constructor
  rw [spectralMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (boltzmann_pos b.val n).le)
    ((summable_boltzmann_iff _).mpr b.property)]
  exact ENNReal.ofReal_lt_top

private theorem atom_integral (r : ℝ) (n : ℕ+) (f : ℝ → ℝ) :
    (∫ x, f x ∂(ENNReal.ofReal (boltzmann r n) • Measure.dirac (energy n))) =
      boltzmann r n * f (energy n) := by
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (boltzmann_pos _ _).le]

theorem spectral_integrable_iff (b : TraceTemperature) (f : ℝ → ℝ) :
    Integrable f (spectralMeasure b) ↔ Summable fun n => boltzmann b.val n * |f (energy n)| := by
  rw [spectralMeasure, integrable_sum_measure_iff]
  simp only [Real.norm_eq_abs,atom_integral]
  exact ⟨And.right,fun h => ⟨fun n => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,h⟩⟩

theorem spectral_integral (b : TraceTemperature) (f : ℝ → ℝ) (h : Integrable f (spectralMeasure b)) :
    (∫ x, f x ∂spectralMeasure b) = ∑' n, boltzmann b.val n * f (energy n) := by
  unfold spectralMeasure at h ⊢
  rw [integral_sum_measure h]
  exact tsum_congr fun n => atom_integral _ n f

/-- The available exponential window has width β−1, the distance to the pole. -/
theorem exponential_window (b : TraceTemperature) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x => Real.exp (a * |x|)) (spectralMeasure b) := by
  let a := (b.val-1)/2
  have ha : 0 < a := half_pos (sub_pos.mpr b.property)
  refine ⟨a,ha,(spectral_integrable_iff _ _).mpr ?_⟩
  have warmer : 1 < b.val-a := by dsimp only [a]; linarith only [b.property]
  apply ((summable_boltzmann_iff _).mpr warmer).congr
  intro n
  have he : 0 ≤ energy n := Real.log_nonneg (by exact_mod_cast n.property)
  rw [abs_of_nonneg he,abs_of_pos (Real.exp_pos _),boltzmann,boltzmann,←Real.exp_add]
  congr 1
  ring

/-- Every polynomial in the energy is absolutely Gibbs summable, also after squaring. -/
theorem polynomial_summable (b : TraceTemperature) (P : Polynomial ℝ) :
    Summable fun n => boltzmann b.val n * |P.eval (energy n)| := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    apply (hp.add hq).of_nonneg_of_le (fun n => mul_nonneg (boltzmann_pos _ n).le (abs_nonneg _))
    intro n
    simp only [Polynomial.eval_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (boltzmann_pos _ _).le
  | monomial k a =>
    apply ((weight_summable b k).mul_left |a|).congr
    intro n
    have he : 0 ≤ energy n := Real.log_nonneg (by exact_mod_cast n.property)
    rw [Polynomial.eval_monomial,abs_mul,abs_of_nonneg (pow_nonneg he k),weight]
    ring

#print axioms exponential_window
#print axioms polynomial_summable

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout
