import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.EntryWindows.GapDeterminant
import Mathlib.Data.Matrix.Block

/-! # Equal-spin and opposite-spin sectors of the two-copy gap generator -/

open Matrix
open scoped Kronecker
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open EntryWindows
noncomputable section
variable {I : Type*} [DecidableEq I]

/-- First come the two equal-spin sectors, then the two opposite-spin sectors. -/
def pairSectors (I : Type*) : (I⊕I)×(I⊕I) ≃ ((I×I)⊕(I×I))⊕((I×I)⊕(I×I)) where
  toFun
    | (.inl i,.inl j) => .inl (.inl (i,j))
    | (.inr i,.inr j) => .inl (.inr (i,j))
    | (.inl i,.inr j) => .inr (.inl (i,j))
    | (.inr i,.inl j) => .inr (.inr (i,j))
  invFun
    | .inl (.inl (i,j)) => (.inl i,.inl j)
    | .inl (.inr (i,j)) => (.inr i,.inr j)
    | .inr (.inl (i,j)) => (.inl i,.inr j)
    | .inr (.inr (i,j)) => (.inr i,.inl j)
  left_inv := by rintro ⟨i,j⟩; cases i <;> cases j <;> rfl
  right_inv := by rintro (a|a) <;> rcases a with (⟨i,j⟩|⟨i,j⟩) <;> rfl

/-- The stationary compression sees only the two diagonal Hamiltonian blocks.
A matrix element between the positive and negative equal-spin sectors
vanishes because each Kronecker summand has an identity factor. -/
theorem stationary_equal_spins (A : Matrix (I⊕I) (I⊕I) ℂ) :
    (reindex (pairSectors I) (pairSectors I) (gapOperator A)).toBlocks₁₁=
      fromBlocks (gapOperator A.toBlocks₁₁) 0 0 (gapOperator A.toBlocks₂₂) := by
  ext p q
  rcases p with (⟨i,j⟩|⟨i,j⟩) <;> rcases q with (⟨k,l⟩|⟨k,l⟩) <;>
    simp [pairSectors,toBlocks₁₁,toBlocks₂₂,Matrix.reindex_apply,Matrix.submatrix_apply,
      gapOperator,Matrix.one_apply]

theorem diagonal_gap (f : I→ℂ) :
    gapOperator (diagonal f)=diagonal (fun p : I×I => f p.1-f p.2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i=k <;> by_cases hj : j=l <;>
    simp [gapOperator,hi,hj]

/-- The signed field has slopes 0, 0, 2, and -2 in the four sectors. -/
theorem sector_slopes :
    let z : I⊕I→ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
    let w : (I×I)⊕(I×I)→ℂ := Sum.elim (fun _ => 2) (fun _ => -2)
    reindex (pairSectors I) (pairSectors I) (gapOperator (diagonal z))=
      diagonal (Sum.elim (fun _ => 0) w) := by
  intro z w
  rw [diagonal_gap]
  ext p q
  by_cases h : p=q
  · subst q
    rcases p with (a|a) <;> rcases a with (⟨i,j⟩|⟨i,j⟩) <;>
      norm_num [z,w,pairSectors,Matrix.reindex_apply,Matrix.submatrix_apply]
  · simp [Matrix.reindex_apply,Matrix.submatrix_apply,h]

#print axioms stationary_equal_spins
#print axioms sector_slopes
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
