import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis
import GaloisForLFunctions.HTGeometry.UnitaryL2OperatorNorm
import Mathlib.Tactic

/-! # Spectral coordinates for the distance from a unitary to a circuit line -/

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses.Threshold
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

theorem radial_chord (p z : ℂ) (hp : ‖p‖=1) (hz : ‖z‖=1) (r : ℝ) :
    ‖p-(r:ℂ)*z‖^2=(1-r)^2+r*‖p-z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_ofReal,
    ←Complex.sq_norm p,←Complex.sq_norm z,hp,hz,one_pow,mul_one,map_mul,
    Complex.conj_ofReal,show p*((r:ℂ)*conj z)=(r:ℂ)*(p*conj z) by ring,Complex.re_ofReal_mul]
  ring

/-- The eigenvalues of the relative unitary compute the distance to
every scalar multiple of the comparison circuit simultaneously. -/
theorem phase_coordinates (U W : unitary (Mat I)) :
    ∃ p : I → ℂ, (∀ i, ‖p i‖=1) ∧ ∀ z : ℂ, ‖U.val-z • W.val‖=‖fun i => p i-z‖ := by
  let R := W⁻¹*U
  obtain ⟨V,p,hp,hV⟩ := SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis R
  have hn (w : ℂ) : ‖U.val-w • W.val‖=‖fun i => p i-w‖ := by
    calc
      _ = ‖star W.val*(U.val-w • W.val)‖ :=
        (CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem W.2)).symm
      _ = ‖R.val-w • 1‖ := by rw [mul_sub,Matrix.mul_smul,(Unitary.mem_iff.mp W.2).1]; rfl
      _ = ‖star V.val*(R.val-w • 1)*V.val‖ := by
        symm
        simpa only [star_star] using l2_opNorm_unitary_conj_eq (Unitary.star_mem V.2) (R.val-w • 1)
      _ = ‖diagonal (fun i => p i-w)‖ := by
        rw [mul_sub,sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,hV,(Unitary.mem_iff.mp V.2).1,
          ←Matrix.diagonal_one,←Matrix.diagonal_smul,Matrix.diagonal_sub]
        simp
      _ = _ := Matrix.l2_opNorm_diagonal _
  exact ⟨p,hp,hn⟩

end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses.Threshold
