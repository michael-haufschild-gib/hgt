import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.WeightedHarmonic.Generator

/-! # Exponentiating the linear skew part of a short unitary arc -/

open Matrix Complex NormedSpace
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Interpolation
open private small_angles from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.ShortArc
open private sine_cubic from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.Scalar
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance sineArcAlgebra (K : ℕ) : CStarAlgebra (Reg K) where

/-- Replacing every principal eigenangle by its sine costs at most one
five-hundredth on the anchored arc. -/
theorem short_arc_linear {K : ℕ} (W : unitary (Reg K)) (hw : ‖W.val-1‖≤1/5) :
    ‖W.val-exp (linearSkew W.val)‖≤1/500 := by
  obtain ⟨V,θ,hW,hθ⟩ := small_angles W hw
  let E (i : Fin K → Bool) := -Real.sin (θ i)
  have hgen : linearSkew W.val=(-Complex.I) • inBasis V (diagonal fun i => (E i:ℂ)) := by
    rw [linearSkew,hW,packet,inBasis_star,←Complex.coe_smul,inBasis_sub,inBasis_smul,inBasis_smul]
    congr 1
    ext i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.diagonal_apply_eq,Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose,smul_eq_mul]
      change (((1/2:ℝ):ℂ)*(phaseValue (θ i)-conj (phaseValue (θ i))))=_
      apply Complex.ext <;>
        simp only [E,Complex.ofReal_neg,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
          Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,phaseValue,
          Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
    · simp [Matrix.star_eq_conjTranspose,h]
  have he : exp (linearSkew W.val)=packet V (fun i => Real.sin (θ i)) := by
    rw [hgen]
    have h := unitaryEvolution_conj_diagonal V.val V.2 E 1
    simp only [unitaryEvolution,one_smul,Complex.ofReal_one,one_mul] at h
    rw [inBasis,h]
    unfold packet inBasis
    apply congrArg (fun d : (Fin K → Bool) → ℂ => V.val*diagonal d*star V.val)
    funext i
    simp only [phaseValue,E,Complex.ofReal_neg,mul_neg,neg_neg,mul_comm]
  rw [he,hW]
  apply packet_distance _ _ _ (by norm_num)
  intro i
  rw [abs_sub_comm]
  exact (sine_cubic _).trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hθ i) 3)
    (by norm_num)).trans (by norm_num))

#print axioms short_arc_linear
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
