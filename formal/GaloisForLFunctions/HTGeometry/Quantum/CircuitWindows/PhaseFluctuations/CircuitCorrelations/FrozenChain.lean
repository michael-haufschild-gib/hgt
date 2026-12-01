import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.SpectralTests
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation

/-! # Occupation at one tenth and circuit correlations on the same frozen chain -/

open Matrix Filter Set MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open SharpOccupation
open private mean_square_le from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.SpectralTests
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- If p is the actual long-time affordable fraction at one tenth, every
phase in the physical energy basis obeys a common commutator bound with
remainder at most 1/50+8(1−p). Every reading killing that commutator
obeys the same bound against a single physical doubled-budget circuit. -/
theorem gaussian_circuit_correlations :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let D := projectiveSpectralMatrix e V
      ∀ s : ℕ, ∃ p : ℝ, (∀ a : ℝ→ℝ,
        Tendsto (fun t => visitFraction H s (1/10) (a t) (a t+t)) atTop (𝓝 p)) ∧
        (∃ T : Reg K, ‖T‖≤1 ∧ ∀ z, Metric.infDist (D z+(T*D z-D z*T))
          (convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)))≤1/50+8*(1-p)) ∧
        ∀ z, ∀ L : Reg K →L[ℝ] ℝ, (∀ T : Reg K, L (T*D z-D z*T)=0) →
          ∃ W∈phaseCircuitMatrixImageAtMost K (s+s), L (D z)≤L W+‖L‖*(1/50+8*(1-p)) := by
  filter_upwards [PhaseBoundary.gaussian_uniform_affordable_fraction] with ω hw k
  intro K H e V D s
  let A := projectiveContinuousCircuitCaptureTarget e V s (1/10)
  let p := volume.real A
  have hA : {y | 1/10<Metric.infDist (D y) (phaseCircuitMatrixImageAtMost K s)}=Aᶜ := by
    ext y
    change (1/10<Metric.infDist (D y) _) ↔ ¬y∈projectiveContinuousCircuitCaptureTarget e V s (1/10)
    rw [mem_projectiveContinuousCircuitCaptureTarget_iff]
    change _ ↔ ¬HasProjectiveCircuitApproximation K (1/10) s (D y)
    rw [hasProjectiveCircuitApproximation_iff_infDist,not_le]
  have hp : volume.real Aᶜ=1-p := by
    rw [measureReal_compl (isClosed_projectiveContinuousCircuitCaptureTarget e V s (1/10)).measurableSet,probReal_univ]
  have hμ := mean_square_le (projectiveSpectralUnitary e V) (continuous_projectiveSpectralMatrix e V) s (1/10)
  change (∫ y, (Metric.infDist (D y) (phaseCircuitMatrixImageAtMost K s))^2)≤
    (1/10:ℝ)^2+4*volume.real {y | 1/10<Metric.infDist (D y) _} at hμ
  rw [hA,hp] at hμ
  obtain ⟨T,hT,hh⟩ := all_phase_correlations e V s
  refine ⟨p,fun a => hw k s (1/10) a,⟨T,hT,fun z => (hh z).trans (by linarith only [hμ])⟩,?_⟩
  intro z L hL
  have h := circuit_spectral_test e V s (1/10) z L hL
  change ∃ W∈phaseCircuitMatrixImageAtMost K (s+s), L (D z)≤L W+‖L‖*(2*(1/10:ℝ)^2+
    8*volume.real {y | 1/10<Metric.infDist (D y) _}) at h
  rw [hA,hp] at h
  norm_num at h ⊢
  exact h

#print axioms gaussian_circuit_correlations
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
