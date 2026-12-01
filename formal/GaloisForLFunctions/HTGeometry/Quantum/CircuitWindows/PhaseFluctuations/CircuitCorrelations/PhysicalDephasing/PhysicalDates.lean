import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.CircuitMean
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension

/-! # The averaging window as physical evolution of the original register -/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Interval
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation
open private back from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.CircuitMean
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat := Matrix I I ℂ

/-- Every entry of the calibrated matrix uses the same symmetric
interval of dates on the original Hamiltonian. -/
theorem laboratory_window_physical (H : selfAdjoint (Mat (I:=I))) (T : ℝ) (Y : Mat (I:=I)) (i j : I) :
    let V := hermitianEigenbasisUnitary H.2.isHermitian
    let U := unitaryEvolution H.val
    let E := H.2.isHermitian.eigenvalues
    inBasis V⁻¹ (laboratoryWindow V E T Y) i j =
      ∫ u in (0:ℝ)..1, inBasis V⁻¹ (U (-(T*(2*u-1)))*Y*U (T*(2*u-1))) i j := by
  intro V U E
  change inBasis V⁻¹ (inBasis V _) i j=_
  rw [back,window_entry]
  have hs (t : ℝ) : inBasis V⁻¹ (U t)=diagonal (fun l => Complex.exp (-(Complex.I*((t:ℂ)*(E l:ℂ))))) := by
    change inBasis V⁻¹ (unitaryEvolution H.val t)=_
    rw [unitaryEvolution_spectral H.2.isHermitian]
    exact back V _
  apply intervalIntegral.integral_congr
  intro u _
  have hm (t : ℝ) : inBasis V⁻¹ (U (-t)*Y*U t)=
      (inBasis V⁻¹ (U (-t))*inBasis V⁻¹ Y)*inBasis V⁻¹ (U t) := by
    rw [inBasis_mul,inBasis_mul]
  simp only [hm,hs,Matrix.mul_diagonal,Matrix.diagonal_mul]
  let z := inBasis V⁻¹ Y i j
  change Complex.exp _*z=Complex.exp _*z*Complex.exp _
  rw [mul_right_comm _ z,←Complex.exp_add]
  congr 2
  push_cast
  ring

#print axioms laboratory_window_physical
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
