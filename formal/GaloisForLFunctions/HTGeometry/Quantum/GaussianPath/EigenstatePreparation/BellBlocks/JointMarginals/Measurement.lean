import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.CommonAtom
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.Stationarity
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.MarkedReflections.MarkedMass

/-! # Eigenstate overlap in a preparation basis from simultaneous spin readings -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
open private diagonal_sum from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.MarkedReflections.MarkedMass
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Joint signs read in a prepared basis. Bounds on the two-spin energy
diagonals control every column of its change-of-basis matrix. -/
theorem prepared_atom (H : selfAdjoint (Mat I)) (W : unitary (Mat I)) {q : ℕ}
    (f : Fin q → I → ℝ) (hf : ∀ j y, |f j y|=1) (A : Fin q → Mat I)
    (hA : ∀ j, A j=W.val*diagonal (fun y => (f j y:ℂ))*star W.val)
    {η : ℝ} (hη : 0≤η) (i x : I)
    (hc : ∀ j k, k<j → ‖energyDiagonal H (A j*A k) i‖≤η) :
    (q:ℝ)^2*‖((H.2.isHermitian.eigenvectorUnitary⁻¹*W).val) i x‖^2≤q+(q:ℝ)^2*η := by
  let V := H.2.isHermitian.eigenvectorUnitary
  let B := V⁻¹*W
  let p (y : I) := ‖B.val i y‖^2
  have hp : ∑ y, p y=1 := by
    have h := congrArg Complex.re (diagonal_sum B (fun _ => 1) i)
    simpa only [diagonal_one,mul_one,(Unitary.mem_iff.mp B.2).2,Matrix.one_apply_eq,
      Complex.one_re,Complex.re_sum,Complex.ofReal_re,p] using h.symm
  apply common_atom p (fun _ => sq_nonneg _) hp f hf hη _ x
  have hpairs (j k : Fin q) : energyDiagonal H (A j*A k) i=
      ((∑ y, p y*(f j y*f k y):ℝ):ℂ) := by
    let g (y : I) : ℂ := (f j y:ℂ)*(f k y:ℂ)
    have he : A j*A k=W.val*diagonal g*star W.val := by
      rw [hA j,hA k]
      simp only [mul_assoc,←mul_assoc (star W.val) W.val,(Unitary.mem_iff.mp W.2).1,one_mul,
        ←mul_assoc (diagonal _ : Mat I) (diagonal _ : Mat I),diagonal_mul_diagonal,g,Pi.mul_def]
    change (star V.val*(A j*A k)*V.val) i i=_
    rw [he]
    have hd := diagonal_sum B g i
    change ((star V.val*W.val)*diagonal g*star (star V.val*W.val)) i i=_ at hd
    rw [star_mul,star_star] at hd
    simp only [mul_assoc] at hd ⊢
    rw [hd]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,p,g]
  have bound (j k : Fin q) (h : k<j) : |∑ y, p y*(f j y*f k y)|≤η := by
    have hb := hc j k h
    rwa [hpairs,Complex.norm_real,Real.norm_eq_abs] at hb
  intro j k hne
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [mul_comm (f j _) (f k _)] using bound k j h
  · exact bound j k h

#print axioms prepared_atom
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
