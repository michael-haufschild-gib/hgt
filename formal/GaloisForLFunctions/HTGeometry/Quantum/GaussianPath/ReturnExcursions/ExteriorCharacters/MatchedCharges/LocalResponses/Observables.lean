import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.ResponseWeights.PauliTrace
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich

/-! # Local energy responses also resolve the subset energy itself -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
open FirstGate.ResponseWeights
noncomputable section

/-- The diagonal expectation of every physical Pauli lies in the unit interval in absolute value. -/
theorem local_bound {n : ℕ} (h : PathShell n) (l : PathLabel n) (i : Fin (n+2) → Bool) :
    |localMean h l i|≤1 := by
  let V := (isSelfAdjoint_pathHamiltonian h).isHermitian.eigenvectorUnitary
  let P := finitePauliMatrix (pathWord l)
  have hU : star V.val*P*V.val∈unitary _ :=
    mul_mem (mul_mem (V⁻¹).2 (finitePauliMatrix_mem_unitary _)) V.2
  exact (Complex.abs_re_le_norm _).trans ((norm_entry_le_l2_opNorm _ i i).trans_eq
    (CStarRing.norm_coe_unitary ⟨_,hU⟩))

/-- If the charge sums match in every physical direction, their energy
detuning is bounded by the same resolution times the sample's coupling mass. -/
theorem energy_resolution {n : ℕ} (h : PathShell n) (w : ℝ) (S T : Finset (Fin (n+2) → Bool))
    (hmatch : ∀ l, |w*((∑ i ∈ S, localMean h l i)-(∑ i ∈ T, localMean h l i))|≤1) :
    let E := (isSelfAdjoint_pathHamiltonian h).isHermitian.eigenvalues
    |w*((∑ i ∈ S, E i)-(∑ i ∈ T, E i))|≤∑ l, |h l| := by
  intro E
  have he (i) : E i=∑ l, h l*localMean h l i := FirstGate.energy_from_local_expectations h i
  have ht (F : Finset (Fin (n+2) → Bool)) :
      (∑ i ∈ F, E i)=∑ l, h l*∑ i ∈ F, localMean h l i := by
    simp only [he,mul_sum]
    exact sum_comm
  rw [ht,ht,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro l _
  rw [←mul_sub,mul_left_comm,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hmatch l) (abs_nonneg _)).trans_eq (mul_one _)

#print axioms energy_resolution
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
