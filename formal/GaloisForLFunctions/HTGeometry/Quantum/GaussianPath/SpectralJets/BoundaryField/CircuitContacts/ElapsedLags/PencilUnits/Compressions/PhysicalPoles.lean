import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SignedSectors
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.BoundaryPoles
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SpinExtension.LastSpinBlocks

/-! # The exceptional terminal clock gaps are precisely the spin-compression gaps -/

open Matrix Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open EntryWindows
open private gapMatrix from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.SpectralReadings
noncomputable section

private theorem gapCurve_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I≃J) (A Z : Matrix I I ℂ) :
    gapCurve (reindex e e A) (reindex e e Z)=gapCurve A Z := by
  let f := e.prodCongr e
  have he : gapMatrix (reindex e e A) (reindex e e Z)=reindex f f (gapMatrix A Z) := by
    ext ⟨i,j⟩ ⟨u,v⟩
    simp [gapMatrix,gapOperator,f,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.one_apply]
  rw [gapCurve,gapCurve,he,Matrix.charpoly_reindex]

private theorem last_axis (n : ℕ) :
    SpinExtension.blocks n (SpinExtension.lastPauli n 2)=signedField (SpinExtension.Config n) := by
  rw [SpinExtension.lastPauli,SpinExtension.blocks_tensor]
  ext i j
  cases i <;> cases j <;> simp [signedField,finiteQubitPauli,Matrix.one_apply,Matrix.diagonal_apply]
  split <;> simp_all

private theorem hermitian_gap {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} (h : A.IsHermitian) :
    (gapOperator A).IsHermitian := by
  change (gapOperator A)ᴴ=gapOperator A
  simp only [gapOperator,conjTranspose_sub,conjTranspose_kronecker,conjTranspose_one,h.eq]

/-- Taking the real part in the finite cut set loses no information.
Every root of each Hermitian gap characteristic polynomial is real. -/
private theorem signed_cuts {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix (I⊕I) (I⊕I) ℂ)
    (h₁ : A.toBlocks₁₁.IsHermitian) (h₂ : A.toBlocks₂₂.IsHermitian) (b : ℝ) :
    b∈lineCuts (gapCurve A (signedField I)).leadingCoeff ↔
      (∃ i j, b=h₁.eigenvalues i-h₁.eigenvalues j) ∨ (∃ i j, b=h₂.eigenvalues i-h₂.eigenvalues j) := by
  classical
  rw [←signed_gap_zero_iff]
  have hn := leadingCoeff_ne_zero.mpr (gapCurve_ne_zero A (signedField I))
  refine ⟨?_,mem_lineCuts hn⟩
  intro hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  have he := (Polynomial.mem_roots hn).mp (Multiset.mem_toFinset.mp hz)
  have hr {M : Matrix I I ℂ} (hM : M.IsHermitian) (hc : (gapOperator M).charpoly.eval z=0) : (z.re:ℂ)=z := by
    have hh := (Polynomial.mem_roots (gapOperator M).charpoly_monic.ne_zero).mpr hc
    rw [(hermitian_gap hM).roots_charpoly_eq_eigenvalues] at hh
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hh
    simp
  obtain ⟨c,hc,hfactor⟩ := signed_gap_factors A
  have hs : (gapCurve A (signedField I)).leadingCoeff.eval z=0 := he
  rw [hfactor,eval_mul,eval_C,eval_mul,mul_eq_zero,mul_eq_zero] at hs
  rw [(hs.resolve_right hc).elim (hr h₁) (hr h₂)]
  exact he

/-- The finite pole set on the actual prefix is the union of the two
within-sector gap sets. Off-diagonal terminal couplings do not enter. -/
theorem physical_boundary_poles (ω : PathPauliDisorder) (k : ℕ) (b : ℝ) :
    let A := pathHamiltonian (pathPauliDisorderShell ω (k+1))
    let h := (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))).isHermitian
    let M := SpinExtension.blocks (k+2) A
    let hM : M.IsHermitian := h.submatrix (SpinExtension.blockConfig (k+2))
    b∈boundaryPoles ω k ↔
      (∃ i j, b=(hM.submatrix Sum.inl).eigenvalues i-(hM.submatrix Sum.inl).eigenvalues j) ∨
      (∃ i j, b=(hM.submatrix Sum.inr).eigenvalues i-(hM.submatrix Sum.inr).eigenvalues j) := by
  intro A h M hM
  unfold boundaryPoles
  rw [←gapCurve_reindex (SpinExtension.blockConfig (k+2)).symm,
    show reindex _ _ (SpinExtension.lastPauli (k+2) 2)=_ from last_axis (k+2)]
  exact signed_cuts M (hM.submatrix Sum.inl) (hM.submatrix Sum.inr) b

#print axioms physical_boundary_poles
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
