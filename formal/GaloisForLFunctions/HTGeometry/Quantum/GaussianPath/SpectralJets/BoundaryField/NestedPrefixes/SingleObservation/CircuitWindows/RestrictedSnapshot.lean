import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.FieldLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.Order.Filter.ENNReal

/-! # Conditional phase bounds on measurable pieces of the terminal field -/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
noncomputable section

/-- Relative phases with the terminal coupling replaced by y. -/
def fieldPhase (ω : PathPauliDisorder) (k : ℕ) (r : Config k) (t y : ℝ) :=
  finiteClockPhasePoint (projectiveFrequency (fun i => -fieldEnergy ω k y i) r) t

/-- An arbitrary measurable restriction on the hidden field multiplies
the closed-target upper bound by the probability of that restriction. -/
theorem restricted_snapshot (ω : PathPauliDisorder) (k : ℕ) (r : Config k)
    (h : ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ)≪volume →
      Tendsto (snapshot ω k r ν) atTop (𝓝 (finiteTorusHaarProbabilityMeasure _)))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ≪volume) (B : Set ℝ) (hB : MeasurableSet B)
    {S : Set (UnitAddTorus {i : Config k // i≠r})} (hS : IsClosed S) {T : ℕ→ℝ}
    (hT : Tendsto T atTop atTop) :
    atTop.limsup (fun n => μ (B∩(fieldPhase ω k r (T n) ⁻¹' S))) ≤ volume S*μ B := by
  by_cases hz : μ B=0
  · have h0 (n : ℕ) : μ (B∩(fieldPhase ω k r (T n) ⁻¹' S))=0 :=
      measure_mono_null inter_subset_left hz
    simp only [h0,hz,mul_zero,Filter.limsup_const,le_refl]
  let ν : ProbabilityMeasure ℝ := ⟨cond μ B,cond_isProbabilityMeasure hz⟩
  have hw := (h ν (cond_absolutelyContinuous.trans hac)).comp hT
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hS
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hu
  have hv (n : ℕ) : (snapshot ω k r ν (T n) : Measure _) S*μ B =
      μ (B∩(fieldPhase ω k r (T n) ⁻¹' S)) := by
    rw [snapshot,ProbabilityMeasure.toMeasure_map,Measure.map_apply_of_aemeasurable _ hS.measurableSet]
    · exact cond_mul_eq_inter' hB (measure_ne_top μ B) _
    · apply Continuous.aemeasurable
      exact continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp
        ((continuous_const.mul ((continuous_fieldEnergy ω k i.val).neg.sub
          (continuous_fieldEnergy ω k r).neg)).div_const _)
  simp_rw [←hv]
  rw [ENNReal.limsup_mul_const_of_ne_top (measure_ne_top μ B)]
  rw [mul_comm (μ B)]
  exact mul_le_mul_left hu (μ B)

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
