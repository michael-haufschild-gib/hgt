import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.SurvivalTrace

/-! # Thermal survival on a countable observation schedule -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open ModeCapacities CoassociativeSplitting PacketReadout NormalizedTrace ContinuousLinearMap

theorem matched_population {A : Response} {t : Duration} (hit : agreesAt A t) (n : ℕ+) :
    population A t n=boltzmann t.val n := by
  let f : Gas := lp.single 2 n (1:ℂ)
  have unit : f n=1 := by simp only [f,lp.single_apply,Pi.single_eq_same]
  have same := congrArg (fun U : Gas →ₗᵢ[ℂ] PairGas => U f (1,n)) hit
  change atTime A t f (1,n)=ModeCapacities.instrument squareRoot t f (1,n) at same
  rw [time_apply,ModeCapacities.instrument_apply,wave,wave,one_mul,unit,mul_one,mul_one] at same
  rw [population,stay,same,kernel_norm _ (emit_pos t.property) (survive_pos t.val),squareRoot.property,
    show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one]
  exact vacuum_probability t.val n

/-- The normalized no-emission operator has the complete trace domain β+t>1. -/
theorem matched_trace {A : Response} {t : Duration} (hit : agreesAt A t) (β : Set.Ici (0:ℝ)) :
    ((survivalOperator A β t).IsTraceClass ↔ 1<β.val+t.val) ∧
    (1<β.val+t.val → opTrace (survivalOperator A β t)=riemannZeta ((β.val+t.val:ℝ):ℂ)) :=
  trace_of_population A t (matched_population hit) β

/-- Even all temperatures and arbitrary input waves at a countable set of times coexist
with every requested alternative reading in every unscheduled time window. -/
theorem zeta_on_schedule (S : Set Duration) (D : Set Probability) (times : S.Countable) (targets : D.Countable) :
    ∃ A : Response, (∀ u v, positive u → positive v → composes A u v) ∧
      alternativeReadings A S D ∧ ∀ t∈S, agreesAt A t ∧ ∀ β : Set.Ici (0:ℝ),
        ((survivalOperator A β t).IsTraceClass ↔ 1<β.val+t.val) ∧
        (1<β.val+t.val → opTrace (survivalOperator A β t)=riemannZeta ((β.val+t.val:ℝ):ℂ)) := by
  obtain ⟨A,grouping,agree,deviations⟩ := countable_schedule S D times targets
  exact ⟨A,grouping,deviations,fun t ht => ⟨agree t ht,matched_trace (agree t ht)⟩⟩

#print axioms matched_trace
#print axioms zeta_on_schedule

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
