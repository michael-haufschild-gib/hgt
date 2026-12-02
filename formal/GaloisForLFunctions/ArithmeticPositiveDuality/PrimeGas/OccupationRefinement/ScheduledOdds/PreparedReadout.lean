import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.ColdSpectrum
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.Thermal
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly.Weights

/-! # Reading every vacuum population from the thermal zeta values at one time -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds

open ModeCapacities PacketReadout PacketCalibration NormalizedTrace ContinuousLinearMap Filter

def prep (b : TraceTemperature) : Set.Ici (0 : ℝ) := ⟨b.val, show (0 : ℝ) ≤ b.val from zero_le_one.trans (show 1 < b.val from b.property).le⟩

/-- A prepared no-emission measurement includes the trace-class assertion. -/
def thermalReading (A : Response) (t : Duration) (b : TraceTemperature) :=
  (survivalOperator A (prep b) t).IsTraceClass ∧
    opTrace (survivalOperator A (prep b) t) = riemannZeta ((b.val+t.val : ℝ) : ℂ)

/-- At any positive observation time, a cold sequence of scalar zeta readings determines
the survival probability of every integer state, including every composite. -/
theorem cold_readings_iff (A : Response) (t : Duration) (b : ℕ → TraceTemperature)
    (cold : Tendsto (fun j => (b j).val) atTop atTop) :
    (∀ j, thermalReading A t (b j)) ↔ ∀ n, population A t n = boltzmann t.val n := by
  have later (j : ℕ) : 1 < (b j).val + t.val := (b j).property.trans (lt_add_of_pos_right _ t.property)
  constructor
  · intro reads
    have sf (j : ℕ) := (trace_domain A t (prep (b j))).mp (reads j).1
    have sg (j : ℕ) : Summable (fun n => boltzmann (b j).val n * boltzmann t.val n) := by
      simpa only [← boltzmann_add] using (summable_boltzmann_iff _).mpr (later j)
    have sums (j : ℕ) : (∑' n, thermalTerm A (prep (b j)) t n) =
        ∑' n, boltzmann (b j).val n * boltzmann t.val n := by
      apply Complex.ofReal_injective
      simp only [← boltzmann_add]
      exact (trace_sum A t _ (reads j).1).symm.trans ((reads j).2.trans (tsum_boltzmann (later j)).symm)
    exact congrFun (recover_populations (f := population A t) (g := boltzmann t.val) (fun n => sq_nonneg _) (fun n => (boltzmann_pos _ n).le)
      _ cold sf sg sums)
  · intro ordinary j
    have result := trace_of_population A t ordinary (prep (b j))
    exact ⟨result.1.mpr (later j), result.2 (later j)⟩

/-- Multiplicative populations at one setting certify the independent-particle
composition law for all positive-capacity instruments. -/
theorem grouping_of_populations (A : Response) (t : Duration)
    (ordinary : ∀ n, population A t n = boltzmann t.val n) : rationalLaw A := by
  apply (composition_iff A (emit_pos t.property) (survive_pos t.val)).mp
  intro m n
  change population A t (m*n) = population A t m * population A t n
  rw [ordinary, ordinary, ordinary, ThermalAssembly.boltzmann_mul]

#print axioms cold_readings_iff
#print axioms grouping_of_populations

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds
