import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout.GibbsMeasure
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography.Observation

/-! # Polynomial energy readings of a surviving Gibbs preparation -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout

open Finset EnergyTomography ModeCapacities PacketReadout NormalizedTrace

/-- Unnormalized output expectation of a polynomial in the energy. -/
def reading (b : TraceTemperature) (u : Population) (P : Polynomial ℝ) : ℝ :=
  ∑' n, boltzmann b.val n * P.eval (energy n) * (u n).val

theorem reading_summable (b : TraceTemperature) (u : Population) (P : Polynomial ℝ) :
    Summable fun n => boltzmann b.val n * P.eval (energy n) * (u n).val := by
  apply Summable.of_norm_bounded (polynomial_summable b P)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (boltzmann_pos _ _),abs_of_nonneg (u n).property.1]
  exact mul_le_of_le_one_right (mul_nonneg (boltzmann_pos _ _).le (abs_nonneg _)) (u n).property.2

theorem excess_sum (b : TraceTemperature) (u v : Population) (P : Polynomial ℝ) :
    reading b u P - reading b v P =
      ∑' n, boltzmann b.val n * P.eval (energy n) * ((u n).val-(v n).val) := by
  rw [reading,reading,←(reading_summable b u P).tsum_sub (reading_summable b v P)]
  exact tsum_congr fun n => (mul_sub _ _ _).symm

/-- The polynomial expectation is a finite combination of readings from the same preparation. -/
theorem reading_moments (b : TraceTemperature) (u : Population) (P : Polynomial ℝ) :
    reading b u P = ∑ k ∈ range (P.natDegree+1), P.coeff k * moment b u k := by
  let term := fun k n => P.coeff k * (EnergyTomography.weight b k n * (u n).val)
  have hs (k : ℕ) : HasSum (term k) (P.coeff k * moment b u k) :=
    (moment_summable b u k).hasSum.mul_left _
  have h := hasSum_sum (s := range (P.natDegree+1)) (fun k _ => hs k)
  apply HasSum.tsum_eq (h.congr_fun ?_)
  intro n
  unfold term EnergyTomography.weight
  rw [Polynomial.eval_eq_sum_range,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem observed (b : TraceTemperature) (A : Response) (t : Duration) (P : Polynomial ℝ) :
    reading b (surviving A t) P = ∑ k ∈ range (P.natDegree+1), P.coeff k * measured A t b k := by
  rw [measured_eq,reading_moments]

/-- The reference value is a finite linear combination of ordinary zeta derivatives at β+t. -/
theorem zeta_reference (b : TraceTemperature) (t : Duration) (P : Polynomial ℝ) :
    (reading b (ordinary t) P : ℂ) = ∑ k ∈ range (P.natDegree+1),
      (P.coeff k : ℂ) * ((-1:ℂ)^k * iteratedDeriv k riemannZeta ((b.val+t.val:ℝ):ℂ)) := by
  rw [reading_moments,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.ofReal_mul,reference,←mul_assoc ((-1:ℂ)^k),←mul_pow]
  simp

#print axioms observed
#print axioms zeta_reference

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout
