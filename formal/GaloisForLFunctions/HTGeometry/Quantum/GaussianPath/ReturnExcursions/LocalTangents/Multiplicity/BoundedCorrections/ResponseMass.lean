import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.CompressedWeights
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.UniformGateCap

/-! # Sparse Pauli responses with bounded total angular weight -/

open Module Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
open private mass_sq_le from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.UniformGateCap
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- Compress any Hermitian response to at most r²+1 Pauli rotations on
an r-dimensional subspace. The total weight is bounded by the Hilbert
space dimension times the operator norm of the original generator. -/
theorem bounded_pauli_response {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : selfAdjoint (Reg N) →ₗ[ℝ] selfAdjoint (Matrix I I ℂ)) (B : selfAdjoint (Reg N)) :
    ∃ d ≤ Fintype.card I^2+1, ∃ (w : Fin d → Fin N → Option (Fin 3)) (a : Fin d → ℝ),
      (∑ i, |a i|)^2 ≤ (4:ℝ)^N*‖B.val‖^2 ∧
      L (∑ i, a i • finitePauliSelfAdjoint (w i))=L B := by
  classical
  letI : FiniteDimensional ℝ (selfAdjoint (Matrix I I ℂ)) :=
    FiniteDimensional.of_injective (selfAdjoint.submodule ℝ (Matrix I I ℂ)).subtype
      (Submodule.injective_subtype _)
  let c := realPauliCoefficient B
  have he : ∑ P, c P • finitePauliSelfAdjoint P=B := by
    apply Subtype.ext
    rw [show (↑(∑ P, c P • finitePauliSelfAdjoint P) : Reg N)=
      ∑ P, (c P:ℂ) • finitePauliMatrix P from
        map_sum (selfAdjoint.submodule ℝ (Reg N)).subtype _ _]
    simpa only [c,pauliCoeff_eq_realPauliCoefficient] using sum_pauliCoeff_smul B.val
  obtain ⟨d,hd,w,a,hc,hr⟩ := sparse_expansion_preserving_weight
    (fun P => L (finitePauliSelfAdjoint P)) c
  refine ⟨d,?_,w,a,?_,?_⟩
  · simpa only [finrank_selfAdjoint_complexMatrix,←sq] using hd
  · rw [hc]
    exact mass_sq_le B
  · simp only [map_sum,map_smul]
    rw [hr]
    simpa only [map_sum,map_smul] using congrArg L he

#print axioms bounded_pauli_response
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
