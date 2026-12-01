import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Packets
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis
import GaloisForLFunctions.HTGeometry.QuantitativeMonomialWallCrossingLaw

/-! # Principal angles of the quotient of two nearby circuit endpoints -/

open Matrix Complex Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Interpolation.Chords
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem principal_angle {z : ℂ} (hz : ‖z‖=1) (hd : ‖z-1‖≤401/1000) :
    |z.arg|≤21/50 := by
  have hne : z≠0 := by intro he; simp [he] at hz
  have hc := Complex.cos_arg hne
  rw [hz,div_one] at hc
  have hchord := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm z,hz,Complex.normSq_one] at hchord
  simp only [map_one,mul_one,one_pow] at hchord
  by_contra! harg
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤21/50)
    (Complex.abs_arg_le_pi z) harg.le
  rw [Real.cos_abs,hc,show (21:ℝ)/50=2*(21/100) by norm_num,Real.cos_two_mul_eq_one_sub] at hcos
  have hstrong : (201:ℝ)/1000 < Real.sin (21/100) := by
    have h := (abs_le.mp (abs_real_sinc_sub_one_le_sq_div_six (21/100))).1
    rw [Real.sinc_of_ne_zero (by norm_num : (21:ℝ)/100≠0)] at h
    linarith only [h]
  nlinarith only [hcos,hchord,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤201/1000) hstrong]

/-- At endpoint distance 0.401 the principal lift has every angle in
[-0.42,0.42]. The bound holds in the original operator norm. -/
theorem principal_packet (U : unitary (Mat I)) (hd : ‖U.val-1‖≤401/1000) :
    ∃ V : unitary (Mat I), ∃ θ : I → ℝ, U.val=packet V θ ∧ ∀ i, |θ i|≤21/50 := by
  obtain ⟨V,p,hp,hV⟩ := SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis U
  have he : U.val=inBasis V (diagonal p) := by
    rw [inBasis,←hV,←mul_assoc V.val,←mul_assoc V.val,
      (Unitary.mem_iff.mp V.2).2,one_mul,mul_assoc,(Unitary.mem_iff.mp V.2).2,mul_one]
  have hphase (i : I) : phaseValue (p i).arg=p i := by
    have h := Complex.norm_mul_exp_arg_mul_I (p i)
    simpa only [hp,Complex.ofReal_one,one_mul,phaseValue] using h
  refine ⟨V,fun i => (p i).arg,?_,?_⟩
  · simpa only [packet,hphase] using he
  have hone : inBasis V 1=1 := by rw [inBasis,mul_one,(Unitary.mem_iff.mp V.2).2]
  have hnorm : ‖U.val-1‖=‖fun i => p i-1‖ := by
    rw [he,←hone,inBasis_sub,inBasis,l2_opNorm_unitary_conj_eq V.2,←Matrix.diagonal_one,
      Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  rw [hnorm] at hd
  exact fun i => principal_angle (hp i) ((norm_le_pi_norm (fun j => p j-1) i).trans hd)

#print axioms principal_packet
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Interpolation.Chords
