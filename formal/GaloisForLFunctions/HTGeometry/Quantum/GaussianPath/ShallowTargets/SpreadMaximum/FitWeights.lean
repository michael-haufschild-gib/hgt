import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadMaximum.ImageWeights
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadPlateau.SupportedNet

/-!
# A fit of small spread puts the image weight inside the light cone

Let ‖U - zV‖ ≤ ε with |z| = 1, U and V unitary and V of spread R. For a
Pauli word P inside L the images U P U^* and V P V^* are within 2ε, and
V P V^* acts on the R-thickening of L. If A contains that thickening, the
coefficients of U P U^* on words not inside A are those of the difference, so
their squares sum to at most ‖U P U^* - V P V^*‖² ≤ 4ε². The weight of
U P U^* on the words inside A is therefore at least 1 - 4ε².
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadMaximum
open UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance instCStarRegFit (K : ℕ) : CStarAlgebra (Reg K) where

variable {K : ℕ}

/-- Conjugations by unitaries within ε of each other, up to a phase, differ by at most 2ε. -/
theorem norm_conj_sub_conj_le {U V P : Reg K} (hU : U ∈ unitary (Reg K))
    (hV : V ∈ unitary (Reg K)) (hP : P ∈ unitary (Reg K)) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖U*P*star U-V*P*star V‖ ≤ 2*‖U-z • V‖ := by
  have hzz : z*star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hz]
    norm_num
  have hZ : (z • V)*P*star (z • V) = V*P*star V := by
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hzz, one_smul]
  set Z : Reg K := z • V with hZdef
  have hsplit : U*P*star U-Z*P*star Z = (U-Z)*P*star U+Z*P*(star U-star Z) := by
    noncomm_ring
  have h1 : ‖(U-Z)*P*star U‖ = ‖U-Z‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU), CStarRing.norm_mul_mem_unitary _ hP]
  have h2 : ‖Z*P*(star U-star Z)‖ = ‖U-Z‖ := by
    rw [hZdef, smul_mul_assoc, smul_mul_assoc, norm_smul, hz, one_mul, Matrix.mul_assoc,
      CStarRing.norm_mem_unitary_mul _ hV, CStarRing.norm_mem_unitary_mul _ hP, ← star_sub,
      norm_star]
  rw [← hZ, hsplit]
  calc ‖(U-Z)*P*star U+Z*P*(star U-star Z)‖ ≤ ‖(U-Z)*P*star U‖+‖Z*P*(star U-star Z)‖ :=
        norm_add_le _ _
    _ = 2*‖U-Z‖ := by rw [h1, h2]; ring

/-- The squared Pauli coefficients of a matrix sum to at most its squared operator norm. -/
theorem sum_normSq_pauliCoeff_le_opNorm_sq (M : Reg K) :
    ∑ W, ‖pauliCoeff M W‖^2 ≤ ‖M‖^2 := by
  have h := le_opNorm_pauliCombination (pauliCoeff M)
  rw [sum_pauliCoeff_smul] at h
  have hnn : 0 ≤ ∑ W, ‖pauliCoeff M W‖^2 := by positivity
  calc ∑ W, ‖pauliCoeff M W‖^2 = Real.sqrt (∑ W, ‖pauliCoeff M W‖^2)^2 := (Real.sq_sqrt hnn).symm
    _ ≤ ‖M‖^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- The words inside A are the words supported in A. -/
theorem image_extendWord (A : Finset (Fin K)) : univ.image (extendWord A) = supportedWords A := by
  ext W
  simp only [mem_image, mem_univ, true_and, supportedWords, mem_filter]
  constructor
  · rintro ⟨Q', rfl⟩ v hv
    exact dif_neg hv
  · intro h
    exact ⟨restrictWord A W, extendWord_restrictWord A h⟩

/-- **Weight inside the light cone at a fit.** -/
theorem fit_weight {R : ℕ} {L A : Finset (Fin K)} (hLA : thicken R L ⊆ A) {U V : Reg K}
    (hU : U ∈ unitary (Reg K)) (hV : V ∈ unitary (Reg K)) (hs : HasSpread R V) {z : ℂ}
    (hz : ‖z‖ = 1) {ε : ℝ} (hfit : ‖U-z • V‖ ≤ ε) (Q : {s // s ∈ L} → Option (Fin 3)) :
    1-4*ε^2 ≤ ∑ Q' : {s // s ∈ A} → Option (Fin 3),
      ‖pauliCoeff (U*finitePauliMatrix (extendWord L Q)*star U) (extendWord A Q')‖^2 := by
  have hP : finitePauliMatrix (extendWord L Q) ∈ unitary (Reg K) := finitePauliMatrix_mem_unitary _
  have hPs : IsSiteSupported L (finitePauliMatrix (extendWord L Q)) :=
    finitePauliMatrix_isSiteSupported_of_eq_none L _ fun v hv => dif_neg hv
  have hX : IsSiteSupported A (V*finitePauliMatrix (extendWord L Q)*star V) :=
    (hs L _ hPs).mono hLA
  have hY : U*finitePauliMatrix (extendWord L Q)*star U ∈ unitary (Reg K) :=
    mul_mem (mul_mem hU hP) (Unitary.star_mem hU)
  have hclose : ‖U*finitePauliMatrix (extendWord L Q)*star U-
      V*finitePauliMatrix (extendWord L Q)*star V‖ ≤ 2*ε :=
    (norm_conj_sub_conj_le hU hV hP hz).trans (by linarith only [hfit])
  have hout : ∑ W ∈ (supportedWords A)ᶜ,
      ‖pauliCoeff (U*finitePauliMatrix (extendWord L Q)*star U) W‖^2 ≤ 4*ε^2 := by
    calc ∑ W ∈ (supportedWords A)ᶜ, ‖pauliCoeff (U*finitePauliMatrix (extendWord L Q)*star U) W‖^2
        = ∑ W ∈ (supportedWords A)ᶜ, ‖pauliCoeff (U*finitePauliMatrix (extendWord L Q)*star U-
            V*finitePauliMatrix (extendWord L Q)*star V) W‖^2 := by
          refine Finset.sum_congr rfl fun W hW => ?_
          rw [pauliCoeff_sub, pauliCoeff_eq_zero_of_supported hX (Finset.mem_compl.mp hW), sub_zero]
      _ ≤ ∑ W, ‖pauliCoeff (U*finitePauliMatrix (extendWord L Q)*star U-
            V*finitePauliMatrix (extendWord L Q)*star V) W‖^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ ≤ ‖U*finitePauliMatrix (extendWord L Q)*star U-V*finitePauliMatrix (extendWord L Q)*star V‖^2 :=
          sum_normSq_pauliCoeff_le_opNorm_sq _
      _ ≤ (2*ε)^2 := pow_le_pow_left₀ (norm_nonneg _) hclose 2
      _ = 4*ε^2 := by ring
  have htot := sum_normSq_pauliCoeff_unitary hY
  rw [← Finset.sum_add_sum_compl (supportedWords A), ← image_extendWord A,
    Finset.sum_image fun x _ y _ h => extendWord_injective A h, image_extendWord A] at htot
  linarith only [htot, hout]

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadMaximum
