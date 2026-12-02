import GaloisForLFunctions.HTGeometry.ShellFamilySimpleSpectrum
import GaloisForLFunctions.HTGeometry.PiMeasureAbsoluteContinuity
import GaloisForLFunctions.HTGeometry.GaussianSignedPermutationInvariance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.GapCoincidence

/-! # Gaussian separation of gap spectra by a single Hermitian witness -/

open Matrix Polynomial MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section

private theorem separable_iff_injective {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    A.charpoly.Separable ↔ Function.Injective hA.eigenvalues := by
  rw [hA.charpoly_eq,Polynomial.separable_prod_X_sub_C_iff]
  exact ⟨fun h x y hxy => h (congrArg (fun z : ℝ => (z:ℂ)) hxy),
    fun h => Complex.ofReal_injective.comp h⟩

/-- A collision-free realization of a linear comparison pencil suffices
for simple spectrum on almost every Gaussian draw of its coefficients. -/
theorem gaussian_simple_pencil {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : Fin m → Matrix I I ℂ) (hP : ∀ j, (P j).IsHermitian)
    (hw : ∃ x : Fin m → ℝ, (∑ j, (x j:ℂ) • P j).charpoly.Separable) :
    ∀ᵐ x ∂centredProductGaussian (Fin m) 1, (∑ j, (x j:ℂ) • P j).charpoly.Separable := by
  classical
  let e := Fintype.equivFin I
  let F (j : Fin m) := Matrix.reindex e e (P j)
  have hF (j : Fin m) : (F j).IsHermitian := (hP j).submatrix e.symm
  have hmat (x : Fin m→ℝ) :
      spectralEnsembleMatrix F x=Matrix.reindex e e (∑ j, (x j:ℂ) • P j) := by
    ext i j
    simp [spectralEnsembleMatrix,F,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.sum_apply]
  let Q := spectralDiscriminantPoly F
  have htest (x : Fin m→ℝ) : (∑ j, (x j:ℂ) • P j).charpoly.Separable ↔ MvPolynomial.eval x Q≠0 := by
    rw [←Matrix.charpoly_reindex e,←hmat,separable_iff_injective (isHermitian_spectralEnsembleMatrix hF x)]
    exact injective_eigenvalues_iff_eval_spectralDiscriminantPoly_ne_zero hF x
  obtain ⟨z,hz⟩ := hw
  have hQ : Q≠0 := fun he => (htest z).mp hz (by rw [he,map_zero])
  have hnull := realMvPolynomial_zero_set_volume_fin m Q hQ
  have hgauss := productGaussian_absolutelyContinuous m (by norm_num : (1:NNReal)≠0) (fun _ => 0) hnull
  have hgood : ∀ᵐ x ∂centredProductGaussian (Fin m) 1, MvPolynomial.eval x Q≠0 := by
    rw [centredProductGaussian,ae_iff]
    simpa only [not_not] using hgauss
  exact hgood.mono fun x hx => (htest x).mpr hx

#print axioms gaussian_simple_pencil
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
