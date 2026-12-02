import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.DiagonalLeading
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.PolynomialLeading
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.SpectralReadings

/-! # The leading field coefficient is the stationary compression's characteristic polynomial -/

open Matrix Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open EntryWindows
noncomputable section
variable {I U V : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V]

private theorem reindex_scalar {L J : Type*} [Fintype L] [Fintype J] [DecidableEq L] [DecidableEq J]
    (e : L≃J) (x : ℂ) : reindex e e (Matrix.scalar L x)=Matrix.scalar J x := by
  ext i j
  simp [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.scalar_apply,Matrix.diagonal_apply]

/-- Every moving diagonal field slope contributes one constant factor.
All dependence on the proposed gap comes from the compression of the
zero-field generator to the stationary two-copy subspace. -/
theorem stationary_gap_polynomial (A Z : Matrix I I ℂ) (e : I×I≃U⊕V) (w : V→ℂ)
    (hw : reindex e e (gapOperator Z)=diagonal (Sum.elim (fun _ : U => 0) w))
    (hn : ∀ j, w j≠0) :
    let M := reindex e e (gapOperator A)
    (gapCurve A Z).natDegree=Fintype.card V ∧
    (gapCurve A Z).leadingCoeff=M.toBlocks₁₁.charpoly*C (∏ j, -w j) := by
  intro M
  let B (x : ℂ) := Matrix.scalar (U⊕V) x-M
  have hneg : diagonal (Sum.elim (fun _ : U => (0:ℂ)) (-w))=
      -diagonal (Sum.elim (fun _ : U => (0:ℂ)) w) := by
    ext i j
    by_cases h : i=j
    · subst j
      cases i <;> simp
    · simp [h]
  have hspec (x : ℂ) : (gapCurve A Z).map (evalRingHom x)=(splitPencil (B x) (-w)).det := by
    apply Polynomial.funext
    intro y
    rw [eval_map,eval_gapCurve,←coe_evalRingHom,RingHom.map_det,RingHom.mapMatrix_apply,
      eval_splitPencil,hneg,←hw,smul_neg,←sub_eq_add_neg,←Matrix.det_reindex_self e
        (Matrix.scalar (I×I) x-gapOperator (A+y • Z)),gapOperator_affine]
    congr 1
    dsimp only [B,M]
    rw [←reindex_scalar e x]
    ext i j
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
    abel
  apply leading_from_specializations _ _ _
    (mul_ne_zero M.toBlocks₁₁.charpoly_monic.ne_zero (C_ne_zero.mpr <|
      Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hn j)))
  · intro x
    rw [hspec]
    exact (splitPencil_top (B x) (-w)).1
  · intro x
    rw [hspec,(splitPencil_top (B x) (-w)).2,eval_mul,eval_C,Matrix.eval_charpoly]
    congr 2
    ext i j
    simp [B,toBlocks₁₁,Matrix.scalar_apply,diagonal_apply]

#print axioms stationary_gap_polynomial
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
