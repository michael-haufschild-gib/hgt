import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.ConditionalGrid
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.SpectralTargets.NullBoundary

/-! # Conditional half-date grid fractions on the physical orbit -/

open Set MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
open SharpOccupation
noncomputable section

/-- Fraction of the observations in F that also lie in B on [a,a+T]. -/
def conditionalShare (B F : Set ℝ) (a T : ℝ) :=
  volume.real (B ∩ F ∩ Icc a (a+T)) / volume.real (F ∩ Icc a (a+T))

theorem conditionalShare_mono {A B : Set ℝ} (h : A ⊆ B) (F : Set ℝ) (a T : ℝ) :
    conditionalShare A F a T ≤ conditionalShare B F a T :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ (inter_subset_inter_left _ h))
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) measureReal_nonneg

open private double_preserves from GaloisForLFunctions.HTGeometry.Quantum.DyadicCircuitCapture

/-- Sampling at twice the observation time preserves the limiting Haar
fraction for every full-date continuity event, uniformly over origins. -/
theorem full_date_fraction {d : ℕ} (E : Fin (d+1)→ℝ) (hi : MaximallyProjectiveEnergy E)
    (F : Set (Fin d→UnitAddCircle)) (hF : MeasurableSet F) (hf : volume (frontier F)=0) (o : ℝ→ℝ) :
    Tendsto (fun T => volume.real ({u : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*u)∈F} ∩
      Icc (o T) (o T+T))/T) atTop (𝓝 (volume.real F)) := by
  let D := doubleSpectralPhase (d:=d)
  have hD : Continuous D := by unfold D doubleSpectralPhase; fun_prop
  have hbd : volume (frontier (D ⁻¹' F))=0 := measure_mono_null (hD.frontier_preimage_subset F)
    (((double_preserves (d:=d)).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans hf)
  have h := PhaseBoundary.uniform_phase_fraction _ (RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent E hi)
    (D ⁻¹' F) (hF.preimage hD.measurable) hbd o
  have ht : finiteClockPhasePoint (RHTower.zeroProjectiveFrequency E) ⁻¹' (D ⁻¹' F) =
      {u : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*u)∈F} := by
    ext u
    let Φ := RHTower.projectivePhysicalPhaseFlowHom E
    change doubleSpectralPhase (Φ u)∈F ↔ Φ (2*u)∈F
    rw [doubleSpectralPhase,two_zsmul,two_mul,map_add]
  rwa [ht,show volume.real (D ⁻¹' F)=volume.real F from
    (double_preserves (d:=d)).measureReal_preimage hF.nullMeasurableSet] at h

/-- Half-date observations on an arbitrary finite shifted grid, conditional
on a full-date Haar continuity set of positive mass. The initial point of
each observation interval may vary with its length. -/
theorem orbit_grid_share {n d : ℕ} {ι : Type*} [Fintype ι] (hn : 64≤n)
    (e : (Fin n→Bool) ≃ Fin (d+1)) (H : selfAdjoint (Register n))
    (hE : MaximallyProjectiveEnergy (fun j => H.2.isHermitian.eigenvalues (e.symm j)))
    (b : ι→ℝ) (F : Set (Fin d→UnitAddCircle)) (hF : MeasurableSet F)
    (hf : volume (frontier F)=0) (hp : 0 < volume.real F) (o : ℝ→ℝ) :
    let E := fun j => H.2.isHermitian.eigenvalues (e.symm j)
    let S := {u : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*u)∈F}
    let B := {u : ℝ | ∃ j, HasProjectiveCircuitApproximation n (3/20)
      (nearHilbertContinuousCircuitBudget n) (unitaryEvolution H.val (u+b j))}
    ∀ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      conditionalShare B S (o T) T < (Fintype.card ι:ℝ)/(2:ℝ)^(31*(2^n/64))+δ := by
  classical
  intro E S B δ hδ
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let Φ := RHTower.projectivePhysicalPhaseFlowHom E
  let A := projectiveContinuousCircuitCaptureTarget e V (nearHilbertContinuousCircuitBudget n) (3/20)
  let Z (j : ι) := (fun θ => θ+Φ (b j)) ⁻¹' A
  let C := ⋃ j, Z j
  let J := doubleSpectralPhase ⁻¹' F
  have hA := isClosed_projectiveContinuousCircuitCaptureTarget e V (nearHilbertContinuousCircuitBudget n) (3/20)
  have hA0 := PhaseBoundary.spectral_target_null e V E hE (nearHilbertContinuousCircuitBudget n) (3/20)
  have hZ (j : ι) : IsClosed (Z j) := hA.preimage (continuous_id.add_const _)
  have hZ0 (j : ι) : volume (frontier (Z j))=0 :=
    measure_mono_null ((continuous_id.add_const (Φ (b j))).frontier_preimage_subset A)
      (((measurePreserving_add_right volume _).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans hA0)
  have hC : IsClosed C := isClosed_iUnion_of_finite hZ
  have hC0 : volume (frontier C)=0 := by
    apply measure_mono_null (t:=⋃ j, frontier (Z j)) _ (measure_iUnion_null_iff.mpr hZ0)
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hC.frontier_subset hx)
    exact mem_iUnion.mpr ⟨j,subset_closure hj,fun hi => hx.2 ((interior_mono (subset_iUnion Z j)) hi)⟩
  have hD : Continuous (doubleSpectralPhase (d:=d)) := by unfold doubleSpectralPhase; fun_prop
  have hJ : MeasurableSet J := hF.preimage hD.measurable
  have hJ0 : volume (frontier J)=0 :=
    measure_mono_null (hD.frontier_preimage_subset F)
      ((double_preserves.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans hf)
  have hCJ0 : volume (frontier (C ∩ J))=0 := measure_mono_null
    ((frontier_inter_subset C J).trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null hC0 hJ0)
  let f := RHTower.zeroProjectiveFrequency E
  have hi := RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent E hE
  have hS : finiteClockPhasePoint f ⁻¹' J = S := by
    ext u
    change doubleSpectralPhase (Φ u)∈F ↔ Φ (2*u)∈F
    rw [doubleSpectralPhase,two_zsmul,two_mul,map_add]
  have hB : finiteClockPhasePoint f ⁻¹' C = B := by
    ext u
    change Φ u ∈ ⋃ j, Z j ↔ _
    rw [mem_iUnion]
    apply exists_congr
    intro j
    change Φ u + Φ (b j)∈A ↔ _
    rw [←map_add]
    exact (physical_circuit_approximation_iff_spectral_capture e H _ _ _).symm
  have hden := full_date_fraction E hE F hF hf o
  have hnum := PhaseBoundary.uniform_phase_fraction f hi (C ∩ J) (hC.measurableSet.inter hJ) hCJ0 o
  rw [preimage_inter,hB,hS] at hnum
  have hquot := hnum.div hden hp.ne'
  have hcount := conditional_half_grid hn e V (fun j => Φ (b j)) F hF
  have hbnd : volume.real (C ∩ J)/volume.real F ≤ (Fintype.card ι:ℝ)/(2:ℝ)^(31*(2^n/64)) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    rwa [mul_comm (volume.real (C ∩ J)) _]
  filter_upwards [hquot.eventually_lt_const (hbnd.trans_lt (lt_add_of_pos_right _ hδ)),
    eventually_gt_atTop (0:ℝ)] with T h hT
  simpa only [Pi.div_apply,div_div_div_cancel_right₀ hT.ne',conditionalShare] using h

#print axioms orbit_grid_share
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
