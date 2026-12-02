import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes.PositiveMeasure

/-! # Outer measure of failure times for the unprepared zeta reading -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes

open Set MeasureTheory ModeCapacities PacketReadout PacketCalibration

/-- At these positive times the unprepared operator fails its trace-class or zeta test. -/
def failureTimes (A : Response) : Set ℝ := {x | ∃ h : 0 < x, ¬ readsZeta A ⟨x,h⟩}

/-- Every measurable part of a time window left outside a measurable hull of the
failures is a region of agreement; positive measure there would force the Born weights. -/
theorem failure_outer_measure (A : Response) (wrong : ¬ UniversalResponse.born A.val)
    {B : Set ℝ} (meas : MeasurableSet B) (above : B ⊆ Ioi 1) :
    volume (B ∩ failureTimes A) = volume B := by
  let E := B ∩ failureTimes A
  let H := toMeasurable volume E
  have covered : E ⊆ H := subset_toMeasurable volume E
  have exactMass : volume H = volume E := measure_toMeasurable E
  have zero : volume (B \ H) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply le_of_not_gt
    intro pos
    apply wrong
    apply (positive_schedule_iff A (meas.diff (measurableSet_toMeasurable volume E)) pos
      (fun _ hx => above hx.1)).mp
    intro t ht
    by_contra misses
    exact ht.2 (covered ⟨ht.1, t.property, misses⟩)
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc
    volume B ≤ volume (B ∩ H) + volume (B \ H) := measure_le_inter_add_sdiff volume B H
    _ = volume (B ∩ H) := by rw [zero, add_zero]
    _ ≤ volume H := measure_mono inter_subset_right
    _ = _ := exactMass

#print axioms failure_outer_measure

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes
