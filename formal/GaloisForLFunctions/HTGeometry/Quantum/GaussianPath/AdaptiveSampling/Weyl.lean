import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.Aliasing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.Weyl.Geometric

/-! # Haar distribution of the surviving phases on affine time lattices -/
open Filter Set MeasureTheory
open scoped Topology
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling
noncomputable section

/-- At every nonresonant step the empirical phase laws converge to Haar,
including after an arbitrary translation of the time origin. -/
theorem affine_phaseLaw {I : Type*} [Fintype I] (ω : I → ℝ) (τ a : ℝ) (hf : FreeAtStep ω τ) :
    Tendsto (integerClockPrefixLaw (fun n => finiteClockPhasePoint ω (a+(n:ℝ)*τ))) atTop
      (𝓝 (finiteTorusHaarProbabilityMeasure I)) := by
  classical
  apply probabilityMeasure_tendsto_of_mFourier_integral_tendsto
  intro m
  rw [finiteTorusHaarProbabilityMeasure_mFourier_integral]
  by_cases hm : m=0
  · subst m
    simp_rw [integral_integerClockPrefixLaw _ _ _ (UnitAddTorus.mFourier _).continuous.measurable,
      mFourier_finiteClockPhasePoint]
    have hd : finiteTorusCharacterDetuning (0 : I → ℤ) ω = 0 := by simp [finiteTorusCharacterDetuning]
    simp [hd,Nat.cast_add_one_ne_zero]
  rw [if_neg hm]
  exact off_resonance_character ω τ a m (fun k he => hm (hf m k he))

/-- Every nonzero period preserves the Haar law after deleting at most one
frequency. Both the step and the origin can be chosen after seeing ω. -/
theorem all_periods_projected_haar {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (ω : I → ℝ) (hi : RationallyIndependentFrequency ω) :
    ∀ τ : ℝ, τ ≠ 0 → ∃ b : I, ∀ a : ℝ,
      Tendsto (integerClockPrefixLaw (fun n => finiteClockPhasePoint
        (fun j : {j : I // j ≠ b} => ω j) (a+(n:ℝ)*τ))) atTop
        (𝓝 (finiteTorusHaarProbabilityMeasure {j : I // j ≠ b})) := by
  intro τ hτ
  obtain ⟨b,hb⟩ := exists_free_deletion ω hi τ hτ
  exact ⟨b,fun a => affine_phaseLaw _ τ a hb⟩

#print axioms all_periods_projected_haar
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling
