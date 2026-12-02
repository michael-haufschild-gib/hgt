import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.PreparedReadout

/-! # The leading population difference in an actual survival operator trace -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds

open ModeCapacities PacketReadout PacketCalibration NormalizedTrace ContinuousLinearMap Filter
open scoped Topology

theorem population_le_one (A : Response) (t : Duration) (n : ℕ+) : population A t n ≤ 1 := by
  let f : Gas := lp.single 2 n (1 : ℂ)
  have unit : f n = 1 := by simp only [f,lp.single_apply,Pi.single_eq_same]
  have bounded := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (atTime A t f) (1,n)
  rw [(atTime A t).norm_map, time_apply, CoassociativeSplitting.wave, one_mul, unit, mul_one] at bounded
  have size : ‖f‖ = 1 := by
    dsimp only [f]
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  rw [size] at bounded
  change ‖device A (emit t.val) (survive t.val) 1 n‖ ^ 2 ≤ 1
  exact (pow_le_pow_left₀ (norm_nonneg _) bounded 2).trans_eq (one_pow 2)

theorem vacuum_one (A : Response) (t : Duration) : population A t 1 = boltzmann t.val 1 := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have id : SquareTest.rayState p 0 = 1 := PNat.coe_injective (pow_zero _)
  have ray := packet_reading A (emit_pos t.property) (survive_pos t.val) p 0
  rw [id, row_zero, div_one] at ray
  apply ray.trans
  exact (ThermalAssembly.boltzmann_unit t.val).symm

theorem prepared_summable (A : Response) (t : Duration) (b : TraceTemperature) :
    Summable (fun n => boltzmann b.val n * population A t n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (boltzmann_pos _ _).le (sq_nonneg _)) _
    ((summable_boltzmann_iff _).mpr b.property)
  exact fun n => mul_le_of_le_one_right (boltzmann_pos _ _).le (population_le_one A t n)

def discrepancy (A : Response) (t : Duration) (b : TraceTemperature) :=
  (opTrace (survivalOperator A (prep b) t)).re - (riemannZeta ((b.val + t.val : ℝ) : ℂ)).re

/-- The measured trace includes all integer states, and absolute convergence above
inverse temperature one follows from normalization of the output wave. -/
theorem discrepancy_series (A : Response) (t : Duration) (b : TraceTemperature) :
    (survivalOperator A (prep b) t).IsTraceClass ∧
    discrepancy A t b = (∑' n, boltzmann b.val n * population A t n) -
      ∑' n, boltzmann b.val n * boltzmann t.val n := by
  have cls := (trace_domain A t (prep b)).mpr (prepared_summable A t b)
  refine ⟨cls, ?_⟩
  rw [discrepancy,trace_sum _ _ _ cls, ← tsum_boltzmann (b.property.trans (lt_add_of_pos_right _ t.property))]
  simp only [Complex.ofReal_re, thermalTerm, prep, ← boltzmann_add]

/-- At the first state whose survival probability may differ, the scaled measured trace
difference converges to that individual probability difference. -/
theorem state_limit (A : Response) (t : Duration) (b : ℕ → TraceTemperature)
    (cold : Tendsto (fun j => (b j).val) atTop atTop) (k : ℕ)
    (earlier : ∀ i < k, population A t i.succPNat = boltzmann t.val i.succPNat) :
    Tendsto (fun j => discrepancy A t (b j) / boltzmann (b j).val k.succPNat)
      atTop (𝓝 (population A t k.succPNat - boltzmann t.val k.succPNat)) := by
  have sg (j : ℕ) : Summable (fun n => boltzmann (b j).val n * boltzmann t.val n) := by
    simpa only [← boltzmann_add] using (summable_boltzmann_iff _).mpr
      ((b j).property.trans (lt_add_of_pos_right _ t.property))
  have limit := first_population_limit (f := population A t) (g := boltzmann t.val)
    (fun _ => sq_nonneg _) (fun n => (boltzmann_pos _ n).le) _ cold
    (fun j => prepared_summable A t (b j)) sg k earlier
  simpa only [(discrepancy_series A t _).2] using limit

#print axioms population_le_one
#print axioms discrepancy_series
#print axioms state_limit

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds
