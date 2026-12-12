import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Algebra
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis
import GaloisForLFunctions.HTGeometry.CircleEmbeddingBiLipschitz
import GaloisForLFunctions.HTGeometry.UnitaryL2OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # A logarithm preserving the full commutant

The principal angle is a scalar function of the phase, even at a
multiple eigenvalue. Thus a gate touching only a given set of wires
has a logarithm commuting with every untouched spin. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open Real
variable {K : ℕ}

private theorem arc (z : ℂ) (hz : ‖z‖=1) : |z.arg| ≤ π/2*‖z-1‖ := by
  have hp := Real.pi_pos
  have he : Complex.exp ((z.arg:ℂ)*Complex.I) = z := by
    simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  have hc : ‖z-1‖ = 2*|sin (z.arg/2)| := by
    have hh := norm_exp_two_pi_sub_one (z.arg/(2*π))
    rw [show 2*(π:ℂ)*((z.arg/(2*π):ℝ):ℂ) = z.arg by push_cast; field_simp,
      he,show π*(z.arg/(2*π))=z.arg/2 by field_simp] at hh
    exact hh
  have h := Real.mul_le_sin (by positivity : 0 ≤ |z.arg|/2)
    (div_le_div_of_nonneg_right (Complex.abs_arg_le_pi z) (by norm_num : (0:ℝ) ≤ 2))
  have hs : sin (|z.arg|/2) ≤ |sin (z.arg/2)| := by
    rcases le_total 0 z.arg with hx|hx
    · rw [abs_of_nonneg hx]
      exact le_abs_self _
    · rw [abs_of_nonpos hx,neg_div,Real.sin_neg]
      exact neg_le_abs _
  rw [hc]
  have hh := h.trans hs
  field_simp at hh
  linarith only [hh]

private theorem diag_comm {I : Type} [Fintype I] [DecidableEq I] (p : I → ℂ)
    (A : Matrix I I ℂ) (h : Commute (diagonal p) A) :
    Commute (diagonal fun i => ((p i).arg:ℂ)) A := by
  show _ * A = A * _
  ext i j
  have he := congrArg (fun B : Matrix I I ℂ => B i j) h.eq
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at he ⊢
  rw [mul_comm (A i j)] at he ⊢
  by_cases hx : A i j = 0
  · simp [hx]
  · rw [mul_right_cancel₀ hx he]

theorem principal (U : unitary (Reg K)) :
    ∃ H : selfAdjoint (Reg K), unitaryEvolution H.val (-1) = U.val ∧
      ‖H.val‖ ≤ π/2*‖U.val-1‖ ∧ ∀ Y : Reg K, Commute U.val Y → Commute H.val Y := by
  obtain ⟨V,p,hp,hv⟩ := SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis U
  let θ i := (p i).arg
  let D : Reg K := diagonal fun i => (θ i : ℂ)
  let H := V.val*D*star V.val
  have hv₁ := (Unitary.mem_iff.mp V.2).1
  have hv₂ := (Unitary.mem_iff.mp V.2).2
  have hD : star D = D := by
    unfold D
    rw [Matrix.star_eq_conjTranspose,diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hH : IsSelfAdjoint H := by
    change star H=H
    unfold H
    rw [star_mul,star_mul,hD,star_star,Matrix.mul_assoc]
  have he : V.val*diagonal p*star V.val = U.val := by
    rw [←hv,←Matrix.mul_assoc,←Matrix.mul_assoc,hv₂,Matrix.one_mul,Matrix.mul_assoc,hv₂,Matrix.mul_one]
  refine ⟨⟨H,hH⟩,?_,?_,?_⟩
  · change unitaryEvolution H (-1)=U.val
    have hphase (i) : Complex.exp (-(Complex.I*(((-1:ℝ):ℂ)*θ i)))=p i := by
      rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,mul_neg,neg_neg,mul_comm]
      simpa only [hp,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (p i)
    unfold H D
    rw [unitaryEvolution_conj_diagonal _ V.2]
    simpa only [hphase] using he
  · have hdist : ‖U.val-1‖=‖fun i => p i-1‖ := by
      have hh : U.val-1 = V.val * (diagonal p-1) * star V.val := by
        rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,he,hv₂]
      rw [hh,l2_opNorm_unitary_conj_eq V.2,←Matrix.diagonal_one,Matrix.diagonal_sub,
        Matrix.l2_opNorm_diagonal]
    change ‖H‖ ≤ _
    unfold H D
    rw [l2_opNorm_unitary_conj_eq V.2,Matrix.l2_opNorm_diagonal,hdist]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (arc _ (hp i)).trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun j => p j-1) i) (by positivity))
  · intro Y hy
    let Z := star V.val*Y*V.val
    have hcomm : Commute (diagonal p) Z := by
      rw [←hv]
      change _ * Z = Z * _
      unfold Z
      simp only [Matrix.mul_assoc]
      rw [←Matrix.mul_assoc V.val (star _),hv₂,Matrix.one_mul,
        ←Matrix.mul_assoc V.val (star _),hv₂,Matrix.one_mul,←Matrix.mul_assoc U.val Y,
        ←Matrix.mul_assoc Y U.val,hy.eq]
    have hh : D*Z=Z*D := (diag_comm _ _ hcomm).eq
    have hleft : V.val*Z=Y*V.val := by
      unfold Z
      rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hv₂,Matrix.one_mul]
    have hright : Z*star V.val=star V.val*Y := by
      unfold Z
      rw [Matrix.mul_assoc,hv₂,Matrix.mul_one]
    change H*Y=Y*H
    unfold H
    rw [Matrix.mul_assoc _ (star _),←hright,←Matrix.mul_assoc,Matrix.mul_assoc V.val D,
      hh,←Matrix.mul_assoc,hleft,Matrix.mul_assoc Y,Matrix.mul_assoc Y]

#print axioms principal

end
end GaloisForLFunctions.HTGeometry.PauliAction
