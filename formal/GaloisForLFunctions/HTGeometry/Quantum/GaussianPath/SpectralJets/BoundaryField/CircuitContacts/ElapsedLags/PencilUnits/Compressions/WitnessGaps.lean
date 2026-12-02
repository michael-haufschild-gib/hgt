import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.GapCoincidence
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SeparatedAxes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw

/-! # Simple comparison spectra for both signs of a terminal bond witness -/

open Matrix Polynomial MeasureTheory Filter Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open NestedPrefixes
noncomputable section

private theorem separated_comparison {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) {r : ℝ}
    (hr : r≠0) (hs : Function.Injective hA.eigenvalues)
    (hgap : ∀ i j : I, ∀ u v : J, u≠v →
      hB.eigenvalues u-hB.eigenvalues v≠(hA.eigenvalues i-hA.eigenvalues j)/r) :
    (gapComparison A B r).charpoly.Separable := by
  rw [gapComparison_separable A B hA hB]
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change hA.eigenvalues i-r*hB.eigenvalues u=hA.eigenvalues j-r*hB.eigenvalues v at he
  have huv : u=v := by
    by_contra h
    exact hgap i j u v h ((eq_div_iff hr).mpr (by linarith only [he]))
  subst v
  exact Prod.ext (hs (by linarith only [he])) rfl

/-- The unshifted prefix and either signed shift give a nondegenerate
comparison, simultaneously for all sufficiently large bond strengths.
The fixed comparison ratio can be chosen after seeing the old chain. -/
theorem gaussian_comparison_witness :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r : ℝ), r≠0 → ∀ᶠ y : ℝ in atTop,
      let A := pathHamiltonian (pathPauliDisorderShell ω (k+1))
      (gapComparison A (boundaryHamiltonian ω k y) r).charpoly.Separable ∧
      (gapComparison A (boundaryHamiltonian ω k (-y)) r).charpoly.Separable := by
  classical
  filter_upwards [gaussian_opposite_field_gaps,gaussian_path_all_prefixes_maximally_projective] with ω hw hbase k r hr
  let hA := (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))).isHermitian
  let C := (univ : Finset (Config k × Config k)).image (fun p => (hA.eigenvalues p.1-hA.eigenvalues p.2)/r)
  have hm (i j : Config k) : (hA.eigenvalues i-hA.eigenvalues j)/r∈C :=
    mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  let e := Fintype.equivFin (Config k)
  let perm (x : ℝ) := (e.trans (Tuple.sort ((boundaryHermitian ω k x).eigenvalues ∘ e.symm))).trans e.symm
  have hval (x : ℝ) (i : Config k) :
      orderedBoundaryEnergy ω k x ((perm x).symm i)=(boundaryHermitian ω k x).eigenvalues i := by
    change (boundaryHermitian ω k x).eigenvalues ((perm x) ((perm x).symm i))=_
    rw [Equiv.apply_symm_apply]
  filter_upwards [hw k C] with y hy
  intro A
  have separate (x : ℝ) (hx : ∀ i j : Config k, i≠j → ∀ b : C,
      orderedBoundaryEnergy ω k x i-orderedBoundaryEnergy ω k x j≠b.val) :
      (gapComparison A (boundaryHamiltonian ω k x) r).charpoly.Separable := by
    apply separated_comparison A _ hA (boundaryHermitian ω k x) hr (hbase k).injective
    intro i j u v huv
    simpa only [hval] using hx ((perm x).symm u) ((perm x).symm v) ((perm x).symm.injective.ne huv)
      ⟨_,hm i j⟩
  exact ⟨separate y (fun i j h b => (hy i j h b).1),separate (-y) (fun i j h b => (hy i j h b).2)⟩

#print axioms gaussian_comparison_witness
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
