import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment.Dirichlet
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.ColdDiscrepancy
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The energy of the surviving gas as a positive operator trace -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment

open ModeCapacities CoassociativeSplitting PacketReadout PacketCalibration NormalizedTrace
open ContinuousLinearMap

private def amplitude (b : TraceTemperature) (n : ℕ+) : ℂ := Real.sqrt (energyWeight b n)

private theorem amplitude_sq (b : TraceTemperature) (n : ℕ+) :
    ‖amplitude b n‖^2 = energyWeight b n := by
  rw [amplitude,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (energyWeight_nonneg b n)]

private theorem summable_sq (b : TraceTemperature) : Summable (fun n => ‖amplitude b n‖^2) :=
  (summable_energyWeight b).congr fun n => (amplitude_sq b n).symm

/-- Prepare with the square root of the energy-weighted Gibbs distribution and select no emission. -/
def energySelected (A : Response) (t : Duration) (b : TraceTemperature) : Gas →L[ℂ] Gas :=
  (vacuumSlice ∘L (atTime A t).toContinuousLinearMap) ∘L
    HilbertSchmidt.diagOp (amplitude b) (summable_sq b)

def energyOperator (A : Response) (t : Duration) (b : TraceTemperature) : Gas →L[ℂ] Gas :=
  (energySelected A t b).adjoint ∘L energySelected A t b

private theorem selected_entry (A : Response) (t : Duration) (b : TraceTemperature) (f : Gas) (n : ℕ+) :
    energySelected A t b f n = device A (emit t.val) (survive t.val) 1 n * (amplitude b n * f n) := by
  change atTime A t (HilbertSchmidt.diagOp _ _ f) (1,n) = _
  rw [time_apply,wave,one_mul,HilbertSchmidt.diagOp_apply]

/-- Energy can be measured on the ordinary surviving output itself, without a second preparation. -/
theorem weighted_output (A : Response) (t : Duration) (b : TraceTemperature) (f : Gas) (n : ℕ+) :
    energySelected A t b f n = (Real.sqrt (energy n) : ℂ) * prepared A (ScheduledOdds.prep b) t f n := by
  have ordinary : prepared A (ScheduledOdds.prep b) t f n =
      device A (emit t.val) (survive t.val) 1 n * ((boltzmann (b.val/2) n : ℂ) * f n) := by
    change atTime A t (lpDiagonalCLM _ _ _ f) (1,n) = _
    rw [time_apply,wave,one_mul,lpDiagonalCLM_apply]
    rfl'
  have half : Real.sqrt (boltzmann b.val n) = boltzmann (b.val/2) n := by
    have square : boltzmann (b.val/2) n ^ 2 = boltzmann b.val n := by
      rw [sq,←boltzmann_add,add_halves]
    rw [←square,Real.sqrt_sq (boltzmann_pos _ _).le]
  have energyPos : 0 ≤ energy n := Real.log_nonneg (by exact_mod_cast n.property)
  rw [selected_entry,ordinary,amplitude,energyWeight,Real.sqrt_mul energyPos,half,Complex.ofReal_mul]
  ring

private theorem basis_energy (A : Response) (t : Duration) (b : TraceTemperature) (n : ℕ+) :
    ‖energySelected A t b (HilbertSchmidt.lpBasis ℕ+ n)‖^2 =
      energyWeight b n * population A t n := by
  let d := device A (emit t.val) (survive t.val)
  have image : energySelected A t b (HilbertSchmidt.lpBasis ℕ+ n) =
      lp.single 2 n (d 1 n * amplitude b n) := by
    apply lp.ext
    funext j
    rw [selected_entry,HilbertSchmidt.lpBasis_apply]
    simp only [lp.single_apply,Pi.single_apply]
    split_ifs with h
    · subst j
      rw [mul_one]
    · rw [mul_zero,mul_zero]
  change _ = energyWeight b n * ‖d 1 n‖^2
  rw [image,lp.norm_single (by norm_num),norm_mul,mul_pow,amplitude_sq,mul_comm]

theorem summable_selected (A : Response) (t : Duration) (b : TraceTemperature) :
    Summable (fun n => energyWeight b n * population A t n) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (energyWeight_nonneg _ _) (sq_nonneg _))
    (fun n => mul_le_of_le_one_right (energyWeight_nonneg _ _) (ScheduledOdds.population_le_one _ _ n))
    (summable_energyWeight b)

/-- The same vacuum selection as the ordinary survival trace measures the energy-weighted population. -/
theorem energy_trace (A : Response) (t : Duration) (b : TraceTemperature) :
    (energyOperator A t b).IsPositive ∧ (energyOperator A t b).IsTraceClass ∧
      opTrace (energyOperator A t b) = ((∑' n, energyWeight b n * population A t n : ℝ) : ℂ) := by
  let basis := HilbertSchmidt.lpBasis ℕ+
  have hs : (energySelected A t b).IsHilbertSchmidt :=
    (isHilbertSchmidt_iff_summable basis).mpr
      ((summable_selected A t b).congr fun n => (basis_energy A t b n).symm)
  refine ⟨isPositive_adjoint_comp_self _,hs.adjoint.comp_isTraceClass hs,?_⟩
  rw [energyOperator,opTrace_comp_eq_tsum_basis hs.adjoint hs basis,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [comp_apply,adjoint_inner_right,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ←Complex.ofReal_pow,basis_energy]

#print axioms weighted_output
#print axioms energy_trace

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment
