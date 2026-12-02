import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography.Spectrum
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime.Continuity

/-! # Energy measurements on the ordinary surviving output -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography

open Filter Set ModeCapacities PacketReadout PacketCalibration ScheduledOdds NormalizedTrace
open ContinuousLinearMap

def surviving (A : Response) (t : Duration) : Population :=
  fun n => ⟨population A t n,sq_nonneg _,population_le_one A t n⟩

def ordinary (t : Duration) : Population :=
  fun n => ⟨boltzmann t.val n,(boltzmann_pos _ _).le,MovingTime.ordinary_le_one t n⟩

/-- Each positive integer is measured in its outgoing no-emission energy state, including composites. -/
theorem output_on_basis (A : Response) (t : Duration) (b : TraceTemperature) (n : ℕ+) :
    prepared A (prep b) t (HilbertSchmidt.lpBasis ℕ+ n) =
      lp.single 2 n (device A (emit t.val) (survive t.val) 1 n * (boltzmann (b.val/2) n : ℂ)) := by
  have entry (f : Gas) (j : ℕ+) : prepared A (prep b) t f j =
      device A (emit t.val) (survive t.val) 1 j * ((boltzmann (b.val/2) j : ℂ) * f j) := by
    change atTime A t (lpDiagonalCLM _ _ _ f) (1,j) = _
    rw [time_apply,CoassociativeSplitting.wave,one_mul,lpDiagonalCLM_apply]
    rfl'
  apply lp.ext
  funext j
  rw [entry,HilbertSchmidt.lpBasis_apply]
  simp only [lp.single_apply,Pi.single_apply]
  split_ifs with h
  · subst j
    rw [mul_one]
  · rw [mul_zero,mul_zero]

/-- Unnormalized energy moment of the surviving output of one Gibbs preparation. -/
def measured (A : Response) (t : Duration) (b : TraceTemperature) (k : ℕ) :=
  ∑' n, energy n^k * ‖prepared A (prep b) t (HilbertSchmidt.lpBasis ℕ+ n)‖^2

theorem measured_sum (A : Response) (t : Duration) (b : TraceTemperature) (k : ℕ) :
    HasSum (fun n => energy n^k * ‖prepared A (prep b) t (HilbertSchmidt.lpBasis ℕ+ n)‖^2)
      (moment b (surviving A t) k) := by
  apply (moment_summable b (surviving A t) k).hasSum.congr_fun
  intro n
  rw [output_on_basis,lp.norm_single (by norm_num),norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (boltzmann_pos _ _).le]
  have half : boltzmann (b.val/2) n ^ 2 = boltzmann b.val n := by
    rw [sq,←boltzmann_add,add_halves]
  rw [half]
  change energy n ^ k * (‖device A (emit t.val) (survive t.val) 1 n‖ ^ 2 * _) =
    (energy n ^ k * _) * ‖device A (emit t.val) (survive t.val) 1 n‖ ^ 2
  ring

theorem measured_eq (A : Response) (t : Duration) (b : TraceTemperature) :
    measured A t b = moment b (surviving A t) := funext fun k => (measured_sum A t b k).tsum_eq

/-- Moments of any two instruments at one inverse temperature agree exactly when every
integer state has the same survival probability, even at different observation times. -/
theorem measurements_iff (A B : Response) (t u : Duration) (b : TraceTemperature) :
    measured A t b = measured B u b ↔ ∀ n, population A t n = population B u n := by
  rw [measured_eq,measured_eq,(moment_injective b).eq_iff]
  exact ⟨fun h n => congrArg Subtype.val (congrFun h n),fun h => funext fun n => Subtype.ext (h n)⟩

private def shifted (b : TraceTemperature) (t : Duration) : TraceTemperature :=
  ⟨b.val+t.val,b.property.trans (lt_add_of_pos_right _ t.property)⟩

/-- The reference values on this output are precisely the signed complex derivatives of zeta. -/
theorem reference (b : TraceTemperature) (t : Duration) (k : ℕ) :
    iteratedDeriv k riemannZeta ((b.val+t.val : ℝ) : ℂ) =
      (-1:ℂ)^k * (moment b (ordinary t) k : ℂ) := by
  have terms : moment (shifted b t) full k = moment b (ordinary t) k := by
    apply tsum_congr
    intro n
    change energy n^k * boltzmann (b.val+t.val) n * 1 =
      energy n^k * boltzmann b.val n * boltzmann t.val n
    rw [boltzmann_add,mul_one,mul_assoc]
  exact (ordinary_derivatives (shifted b t) k).trans (congrArg (fun r : ℝ => (-1:ℂ)^k * (r:ℂ)) terms)

/-- All moment readings vary continuously under pointwise convergence of bounded populations. -/
theorem moment_continuous (b : TraceTemperature) (k : ℕ) : Continuous (fun u : Population => moment b u k) := by
  refine continuous_tsum (f := fun n (u : Population) => weight b k n * (u n).val)
    ?_ (weight_summable b k) ?_
  · intro n
    have ev : Continuous (fun u : Population => u n) := continuous_apply n
    exact continuous_const.mul (continuous_subtype_val.comp ev)
  · intro n u
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _ _) (u n).property.1)]
    exact mul_le_of_le_one_right (weight_nonneg _ _ _) (u n).property.2

#print axioms output_on_basis
#print axioms measured_sum
#print axioms measurements_iff
#print axioms reference
#print axioms moment_continuous

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography
