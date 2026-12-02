import GaloisForLFunctions.HTGeometry.ColumnDegreeDeterminant

/-! # Highest field coefficient for a pencil with a diagonal moving block -/

open Polynomial Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section
variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Only the second diagonal block carries the field variable. -/
def splitPencil (A : Matrix (I⊕J) (I⊕J) R) (w : J→R) : Matrix (I⊕J) (I⊕J) R[X] :=
  fromBlocks (A.toBlocks₁₁.map C) (A.toBlocks₁₂.map C) (A.toBlocks₂₁.map C)
    (fun i j => C (A (.inr i) (.inr j))+X*C (diagonal w i j))

omit [Fintype I] [Fintype J] in
/-- Evaluating the pencil adds a diagonal slope supported on the moving block. -/
theorem eval_splitPencil (A : Matrix (I⊕J) (I⊕J) R) (w : J→R) (y : R) :
    (splitPencil A w).map (evalRingHom y)=A+y • diagonal (Sum.elim (fun _ => 0) w) := by
  ext i j
  cases i <;> cases j <;>
    simp [splitPencil,Matrix.diagonal_apply,Matrix.map_apply,smul_eq_mul] <;>
      first | rfl | simp only [mul_comm]

/-- The highest possible coefficient uses every moving diagonal entry.
The other columns contribute the determinant on the stationary subspace. -/
theorem splitPencil_top (A : Matrix (I⊕J) (I⊕J) R) (w : J→R) :
    let M := splitPencil A w
    M.det.natDegree≤Fintype.card J ∧
    M.det.coeff (Fintype.card J)=A.toBlocks₁₁.det*∏ j, w j := by
  classical
  intro M
  let d : I⊕J→ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hd : (∑ j, d j)=Fintype.card J := by simp [d,Fintype.sum_sum_type]
  have hentry (i j : I⊕J) : (M i j).natDegree≤d j := by
    cases i with
    | inl i => cases j <;> simp [M,splitPencil,d]
    | inr i =>
      cases j with
      | inl j => simp [M,splitPencil,d]
      | inr j =>
        change (C (A (.inr i) (.inr j))+X*C (diagonal w i j)).natDegree ≤ 1
        apply (natDegree_add_le ..).trans
        apply max_le (by simp)
        calc (X*C (diagonal w i j)).natDegree ≤ (X : R[X]).natDegree+(C (diagonal w i j)).natDegree :=
               Polynomial.natDegree_mul_le
             _ ≤ 1 := by rw [natDegree_C,add_zero]; exact natDegree_X_le
  have htop : (Matrix.of fun i j => (M i j).coeff (d j))=
      fromBlocks A.toBlocks₁₁ (0 : Matrix I J R) A.toBlocks₂₁ (diagonal w) := by
    ext i j
    cases i <;> cases j <;> simp [M,splitPencil,d]
  constructor
  · rw [Matrix.det_apply,←hd]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro σ _
    exact (Polynomial.natDegree_smul_le ..).trans ((Polynomial.natDegree_prod_le ..).trans
      (Finset.sum_le_sum fun j _ => hentry (σ j) j))
  · rw [←hd,←Matrix.det_diagonal,←Matrix.det_fromBlocks_zero₁₂ A.toBlocks₁₁ A.toBlocks₂₁ (diagonal w),←htop,
      Matrix.det_apply,Matrix.det_apply,Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Polynomial.coeff_smul]
    congr 1
    exact coeff_prod_of_natDegree_le' Finset.univ (fun j => M (σ j) j) d (fun j _ => hentry (σ j) j)

#print axioms splitPencil_top
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
