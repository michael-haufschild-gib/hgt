import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.Minimizers
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.MaximumMean
import GaloisForLFunctions.HTGeometry.ProjectiveSpectralRandomizedCircuitHardIntervalLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.PrefixPhaseHorizon
import GaloisForLFunctions.RHTower.PrimeTorsionAutonomousCircuitPolygon

/-! # Circuit correlations on every torsion grid of the physical eigenbasis -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Sampling
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- The same minimizing circuits control simultaneous translations of
all grid points in the actual energy frame, at every grid resolution and
budget. The quadratic price uses their exact squared operator distances. -/
theorem physical_grid (k : ℕ) (ω : PathPauliDisorder) (q s : ℕ) :
    let K := k+3
    let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
      isSelfAdjoint_pathHamiltonian _⟩
    let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
    let V := hermitianEigenbasisUnitary H.2.isHermitian
    let X := Fin (2^K-1) → ZMod (q+1)
    let D (x : X) := projectiveSpectralUnitary e V (fun i => RHTower.zmodUnitAddCirclePhaseHom (q+1) (x i))
    let d (x : X) := Metric.infDist (D x).val (phaseCircuitMatrixImageAtMost K s)
    ∃ A : X → unitary (Reg K), (∀ x, (A x).val∈phaseCircuitMatrixImageAtMost K s ∧
      ‖(D x).val-(A x).val‖=d x) ∧
      let T := matrixMean (fun x => (A x).val*star (D x).val)
      ∀ z : X, let F := matrixMean (fun x => (A (z+x)).val*star (A x).val)
        ‖F-(D z).val-(T*(D z).val-(D z).val*T)‖≤2*((Fintype.card X:ℝ)⁻¹*∑ x, d x^2) := by
  intro K H e V X D d
  apply finite_phase_correlations D D _ s
  intro z x
  apply Subtype.ext
  change projectiveSpectralMatrix e V _=projectiveSpectralMatrix e V _*projectiveSpectralMatrix e V _
  rw [phase_mul]
  congr 1
  funext i
  exact map_add (RHTower.zmodUnitAddCirclePhaseHom (q+1)) (z i) (x i)

#print axioms physical_grid
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
