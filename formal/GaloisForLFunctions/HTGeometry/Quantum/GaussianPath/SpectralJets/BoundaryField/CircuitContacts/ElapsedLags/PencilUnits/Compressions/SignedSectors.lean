import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.Stationary
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinPairs

/-! # Candidate poles from the two spin compressions -/

open Matrix Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open EntryWindows
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The field slope is +1 on one terminal spin sector and −1 on the other. -/
def signedField (I : Type*) [DecidableEq I] : Matrix (I⊕I) (I⊕I) ℂ :=
  diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

/-- The transverse blocks disappear from the leading coefficient. Each
root belongs to one of the two stationary gap spectra. -/
theorem signed_gap_factors (A : Matrix (I⊕I) (I⊕I) ℂ) :
    ∃ c : ℂ, c≠0 ∧ (gapCurve A (signedField I)).leadingCoeff=
      (gapOperator A.toBlocks₁₁).charpoly*(gapOperator A.toBlocks₂₂).charpoly*C c := by
  let w : (I×I)⊕(I×I)→ℂ := Sum.elim (fun _ => 2) (fun _ => -2)
  have hw (j) : w j≠0 := by cases j <;> norm_num [w]
  refine ⟨∏ j, -w j,Finset.prod_ne_zero_iff.mpr (fun j _ => neg_ne_zero.mpr (hw j)),?_⟩
  have h := (stationary_gap_polynomial A (signedField I) (pairSectors I) w sector_slopes hw).2
  rw [stationary_equal_spins,Matrix.charpoly_fromBlocks_zero₁₂] at h
  exact h

/-- A real pole candidate is exactly an oriented energy gap within
one spin sector, including multiplicities and coincident spectra. -/
theorem signed_gap_zero_iff (A : Matrix (I⊕I) (I⊕I) ℂ)
    (h₁ : A.toBlocks₁₁.IsHermitian) (h₂ : A.toBlocks₂₂.IsHermitian) (b : ℝ) :
    (gapCurve A (signedField I)).leadingCoeff.eval (b:ℂ)=0 ↔
      (∃ i j, b=h₁.eigenvalues i-h₁.eigenvalues j) ∨
      (∃ i j, b=h₂.eigenvalues i-h₂.eigenvalues j) := by
  classical
  obtain ⟨c,hc,he⟩ := signed_gap_factors A
  have roots (M : Matrix I I ℂ) (hM : M.IsHermitian) :
      (gapOperator M).charpoly.eval (b:ℂ)=0 ↔ ∃ i j, b=hM.eigenvalues i-hM.eigenvalues j := by
    rw [Matrix.eval_charpoly,gap_determinant M hM,Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨⟨i,j⟩,_,hp⟩
      exact ⟨i,j,Complex.ofReal_injective (by rw [Complex.ofReal_sub]; exact sub_eq_zero.mp hp)⟩
    · rintro ⟨i,j,hb⟩
      exact ⟨(i,j),Finset.mem_univ _,by rw [hb,Complex.ofReal_sub,sub_self]⟩
  simp only [he,eval_mul,eval_C,mul_eq_zero,hc,or_false,roots _ h₁,roots _ h₂]

#print axioms signed_gap_zero_iff
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
