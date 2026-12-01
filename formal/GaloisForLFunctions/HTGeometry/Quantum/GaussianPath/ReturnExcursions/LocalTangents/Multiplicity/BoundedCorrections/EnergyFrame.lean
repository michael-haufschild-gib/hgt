import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.ResponseMass
import GaloisForLFunctions.HTGeometry.UnitaryL2OperatorNorm
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Correcting a prescribed set of levels in an arbitrary energy basis -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
noncomputable section
private abbrev Bits (N : ℕ) := Fin N → Bool
private abbrev Reg (N : ℕ) := Matrix (Bits N) (Bits N) ℂ

private def readBlock {I : Type*} [Fintype I] (J : Finset I) :
    selfAdjoint (Matrix I I ℂ) →ₗ[ℝ] selfAdjoint (Matrix J J ℂ) where
  toFun H := ⟨H.val.submatrix Subtype.val Subtype.val,H.2.isHermitian.submatrix _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On a selected spectral block an arbitrary real diagonal can be matched
exactly with at most r²+1 Pauli terms. The same combination has bounded
angular weight in the physical basis. -/
theorem sparse_frame_diagonal {N : ℕ} (V : unitary (Reg N)) (J : Finset (Bits N))
    (f : Bits N → ℝ) :
    ∃ d ≤ J.card^2+1, ∃ (w : Fin d → Fin N → Option (Fin 3)) (a : Fin d → ℝ),
      let B := ∑ i, a i • finitePauliSelfAdjoint (w i)
      (∑ i, |a i|)^2 ≤ (4:ℝ)^N*‖f‖^2 ∧ ∀ j∈J, ∀ k∈J,
        (star V.val*B.val*V.val) j k=diagonal (fun i => (f i:ℂ)) j k := by
  let φ := Unitary.conjStarAlgAut ℂ (Reg N) V
  let M : Reg N := diagonal fun i => (f i:ℂ)
  have hM : IsSelfAdjoint M := isHermitian_diagonal_iff.mpr (fun _ => by simp [IsSelfAdjoint])
  let H : selfAdjoint (Reg N) := ⟨φ M,by
    change star (φ M)=φ M
    rw [←map_star,hM.star_eq]⟩
  let L := (readBlock J).comp (finiteMatrixSelfAdjointConjugationLinearMap V.val)
  obtain ⟨d,hd,w,a,hc,hm⟩ := bounded_pauli_response L H
  refine ⟨d,by simpa only [Fintype.card_coe] using hd,w,a,?_⟩
  intro B
  have hnorm : ‖H.val‖≤‖f‖ := by
    change ‖V.val*M*star V.val‖≤_
    rw [l2_opNorm_unitary_conj_eq V.property,l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
    intro i
    simpa only [Complex.norm_real] using (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mp le_rfl i
  refine ⟨hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg H.val) hnorm 2) (by positivity)),?_⟩
  intro j hj k hk
  have he := congrArg (fun X : selfAdjoint (Matrix J J ℂ) => X.val ⟨j,hj⟩ ⟨k,hk⟩) hm
  change (φ.symm B.val) j k=(φ.symm (φ M)) j k at he
  rw [StarAlgEquiv.symm_apply_apply] at he
  simpa only [φ,Unitary.conjStarAlgAut_symm_apply,M] using he

#print axioms sparse_frame_diagonal
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
