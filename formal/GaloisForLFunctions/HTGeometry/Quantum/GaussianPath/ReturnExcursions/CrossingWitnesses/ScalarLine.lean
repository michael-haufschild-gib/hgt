import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis
import GaloisForLFunctions.HTGeometry.UnitaryL2OperatorNorm
import Mathlib.Tactic

/-! # Distance to complex multiples of a unitary at a robust crossing -/

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem radial_chord (p z : ℂ) (hp : ‖p‖=1) (hz : ‖z‖=1) (r : ℝ) :
    ‖p-(r:ℂ)*z‖^2=(1-r)^2+r*‖p-z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_ofReal,
    ←Complex.sq_norm p,←Complex.sq_norm z,hp,hz,one_pow,mul_one,map_mul,
    Complex.conj_ofReal,show p*((r:ℂ)*conj z)=(r:ℂ)*(p*conj z) by ring,Complex.re_ofReal_mul]
  ring

/-- A separating projective distance also separates from all complex
multiples. Squaring the radial chord loses only the quartic term. -/
theorem scalar_line_gap (U W : unitary (Mat I)) {a : ℝ} (ha : 0<a)
    (h : ∀ z : ℂ, ‖z‖=1 → a≤‖U.val-z • W.val‖) (c : ℂ) :
    a^2-a^4/4 ≤ ‖U.val-c • W.val‖^2 := by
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
  let z := Complex.exp ((c.arg:ℂ)*Complex.I)
  have hz : ‖z‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hc : (‖c‖:ℂ)*z=c := Complex.norm_mul_exp_arg_mul_I _
  have hf := h z hz
  rw [hn] at hf
  obtain ⟨i,hi⟩ : ∃ i, a≤‖p i-z‖ := by
    by_contra! hsmall
    exact hf.not_gt ((pi_norm_lt_iff ha).mpr hsmall)
  have hrad := radial_chord (p i) z (hp i) hz ‖c‖
  rw [hc] at hrad
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hi 2) (norm_nonneg c)
  have he := sq_nonneg (‖c‖-1+a^2/2)
  rw [hn]
  exact (show a^2-a^4/4≤‖p i-c‖^2 by nlinarith only [hrad,hl,he]).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (fun j => p j-c) i) 2)

#print axioms scalar_line_gap

/-- Inverting the comparison phase exchanges the unitaries. -/
theorem reverse_phase (U W : Mat I) (z : ℂ) (hz : ‖z‖=1) :
    ‖W-z • U‖=‖U-conj z • W‖ := by
  have hzz : conj z*z=1 := by rw [Complex.conj_mul',hz]; norm_num
  calc
    _ = ‖conj z • (W-z • U)‖ := by rw [norm_smul,Complex.norm_conj,hz,one_mul]
    _ = _ := by rw [smul_sub,smul_smul,hzz,one_smul,norm_sub_rev]

end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses
