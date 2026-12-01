import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.MaximumMean
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.ShortWord
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation
import GaloisForLFunctions.HTGeometry.ProjectiveSpectralRandomizedCircuitHardIntervalLaw

/-! # An affordable anchor at every target phase -/

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation.Chords
open private phased from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- If a majority of phases fits budget s at one tenth, every phase
has a doubled-budget physical anchor at distance at most one fifth. -/
theorem majority_anchor {K d s : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (hp : 1/2<volume.real (projectiveContinuousCircuitCaptureTarget e V s (1/10)))
    (z : Fin d → UnitAddCircle) :
    ∃ A : unitary (Reg K), A.val∈phaseCircuitMatrixImageAtMost K (s+s) ∧
      ‖projectiveSpectralMatrix e V z-A.val‖≤1/5 := by
  let G := projectiveContinuousCircuitCaptureTarget e V s (1/10)
  have hG : MeasurableSet G := (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet
  letI : (volume : Measure (Fin d → UnitAddCircle)).IsNegInvariant :=
    ⟨(volume_preserving_pi (fun _ : Fin d => volume.measurePreserving_neg (G:=UnitAddCircle))).map_eq⟩
  have hx : ∃ x∈G, z-x∈G := by
    by_contra! hn
    have hsub : G⊆(fun x => z-x) ⁻¹' Gᶜ := fun x hx => hn x hx
    have hpre : volume.real ((fun x => z-x) ⁻¹' Gᶜ)=volume.real Gᶜ :=
      congrArg ENNReal.toReal ((volume.measurePreserving_sub_left z).measure_preimage hG.compl.nullMeasurableSet)
    have h := measureReal_mono (μ:=volume) hsub
    rw [hpre,measureReal_compl hG,probReal_univ] at h
    change 1/2<volume.real G at hp
    linarith only [h,hp]
  obtain ⟨x,hx,hy⟩ := hx
  have h₁ := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hx
  have h₂ := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hy
  have h := LocalPatches.approx_product (projectiveSpectralUnitary e V (z-x)).2 h₁ h₂
  change HasProjectiveCircuitApproximation K (1/10+1/10) (s+s)
    (projectiveSpectralMatrix e V x*projectiveSpectralMatrix e V (z-x)) at h
  rw [phase_mul,show x+(z-x)=z by abel] at h
  obtain ⟨w,hw,C,hC,hfit⟩ := h
  exact ⟨phased C w hw,mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨w,hw,C,hC,rfl⟩,
    hfit.trans (by norm_num)⟩

#print axioms majority_anchor
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
