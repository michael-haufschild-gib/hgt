import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.RestrictedSnapshot
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.PhaseLaws.RandomTranslations
import GaloisForLFunctions.HTGeometry.SingleOrbitPlateauWindow

/-! # Phase observations after an origin selected using the hidden field -/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open PrescribedTimes.PhaseLaws PrefixCouplings
noncomputable section

/-- Each nonconstant balanced action has a density even under an arbitrary
absolutely continuous change of law of the terminal field. -/
private theorem gaussian_terminal_actions :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r : Config k) (ν : ProbabilityMeasure ℝ),
      (ν : Measure ℝ)≪volume → ∀ m : {i : Config k // i≠r} → ℤ, m≠0 →
        (ν : Measure ℝ).map (fun y => -finiteTorusCharacterDetuning m
          (projectiveFrequency (fun i => -fieldEnergy ω k y i) r))≪volume := by
  filter_upwards [gaussian_ordered_null_frequencies] with ω hω k r ν hac m hm
  let c := liftPacket r m
  have hc : c≠0 := by
    intro h
    apply hm
    funext j
    simpa only [c,lift_off_anchor,Pi.zero_apply] using congrFun h j.val
  let A (y : ℝ) := ∑ i, (c i:ℝ)*fieldEnergy ω k y i
  have hA : Continuous A := continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_fieldEnergy ω k i)
  have heq : (fun y => -finiteTorusCharacterDetuning m
      (projectiveFrequency (fun i => -fieldEnergy ω k y i) r))=A := by
    funext y
    rw [←lift_energy]
    simp only [A,c,mul_neg,Finset.sum_neg_distrib,neg_neg]
  rw [heq]
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hz
  rw [Measure.map_apply hA.measurable hS]
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) (-ω (terminalCoordinate k))).quasiMeasurePreserving
  filter_upwards [hac.ae_le (hshift.ae (hω k S hz))] with y hy
  simpa only [A,fieldEnergy,sub_eq_add_neg,mem_preimage,c] using hy c hc (lift_sum r m)

/-- On a measurable portion of the field law, a measurable origin using
this very same field only weights the Fourier characters by unit phases.
The additional delay is held fixed on each conditional experiment. -/
theorem gaussian_shifted_restriction :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r : Config k) (μ : Measure ℝ)
      [IsProbabilityMeasure μ], μ≪volume → ∀ o : ℝ→ℝ, Measurable o → ∀ B : Set ℝ, MeasurableSet B →
      ∀ S : Set (UnitAddTorus {i : Config k // i≠r}), IsClosed S → ∀ T : ℕ→ℝ, Tendsto T atTop atTop →
        atTop.limsup (fun n => μ (B∩{y | fieldPhase ω k r (o y+T n) y∈S})) ≤ volume S*μ B := by
  filter_upwards [gaussian_terminal_actions] with ω hw k r μ _ hac o ho B hB S hS T hT
  by_cases hz : μ B=0
  · have h0 (n : ℕ) : μ (B∩{y | fieldPhase ω k r (o y+T n) y∈S})=0 :=
      measure_mono_null inter_subset_left hz
    simp only [h0,hz,mul_zero,Filter.limsup_const,le_refl]
  let ν : ProbabilityMeasure ℝ := ⟨cond μ B,cond_isProbabilityMeasure hz⟩
  let f (y : ℝ) := projectiveFrequency (fun i => -fieldEnergy ω k y i) r
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    ((continuous_fieldEnergy ω k i.val).neg.sub (continuous_fieldEnergy ω k r).neg).measurable
  let u (y : ℝ) := fieldPhase ω k r (o y) y
  have hu : Measurable u := measurable_pi_lambda _ fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).measurable.comp ((ho.mul ((measurable_pi_apply i).comp hf)).div_const _)
  have hh := ((translatedSnapshot_haar ν f hf u hu
    (hw k r ν (cond_absolutelyContinuous.trans hac))).mono_left atTop_le_cocompact).comp hT
  have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hh hS
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hupper
  have heq (n : ℕ) : (translatedSnapshot ν f hf u hu (T n) : Measure _) S*μ B=
      μ (B∩{y | fieldPhase ω k r (o y+T n) y∈S}) := by
    rw [translatedSnapshot,ProbabilityMeasure.toMeasure_map,Measure.map_apply_of_aemeasurable _ hS.measurableSet]
    · change (cond μ B) ((fun y => u y+finiteClockPhasePoint (f y) (T n)) ⁻¹' S)*μ B=_
      rw [cond_mul_eq_inter' hB (measure_ne_top μ B)]
      congr 1
      ext y
      simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,fieldPhase,finiteClockPhasePoint_add,u,f]
    · exact (hu.add (measurable_pi_lambda _ fun i => (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
        ((((measurable_pi_apply i).comp hf).const_mul _).div_const _))).aemeasurable
  simp_rw [←heq]
  rw [ENNReal.limsup_mul_const_of_ne_top (measure_ne_top μ B),mul_comm (μ B)]
  exact mul_le_mul_left hupper _

#print axioms gaussian_shifted_restriction
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
