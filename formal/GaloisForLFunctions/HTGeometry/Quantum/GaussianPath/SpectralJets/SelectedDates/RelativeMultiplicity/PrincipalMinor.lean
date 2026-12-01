import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Independent diagonal phases force matrix rank -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
noncomputable section
variable {F L I : Type*} [Field F] [Field L] [Algebra F L] [Fintype I] [DecidableEq I]

private def formalResidual (W : Matrix I I F) : Matrix I I (MvPolynomial I F) :=
  diagonal MvPolynomial.X - (MvPolynomial.C : F →+* MvPolynomial I F).mapMatrix W

private theorem evaluate_residual {A : Type*} [CommRing A] [Algebra F A]
    (q : I → A) (W : Matrix I I F) :
    (MvPolynomial.aeval q).toRingHom.mapMatrix (formalResidual W) =
      diagonal q - (algebraMap F A).mapMatrix W := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [formalResidual,RingHom.mapMatrix_apply]
  · simp [formalResidual,RingHom.mapMatrix_apply,h]

/-- Subtracting a fixed matrix from a diagonal matrix with algebraically
independent entries leaves a nonsingular matrix. Specializing all diagonal
variables to the same indeterminate gives the monic characteristic polynomial. -/
theorem independent_diagonal_det (p : I → L) (hp : AlgebraicIndependent F p)
    (W : Matrix I I F) : (diagonal p - (algebraMap F L).mapMatrix W).det ≠ 0 := by
  classical
  let M := formalResidual W
  have hM : M.det≠0 := by
    intro hz
    let f := MvPolynomial.aeval (R:=F) (fun _ : I => (Polynomial.X : Polynomial F))
    have hchar : f.toRingHom.mapMatrix M=W.charmatrix := evaluate_residual _ W
    have hh := f.toRingHom.map_det M
    rw [hz,map_zero,hchar] at hh
    exact W.charpoly_monic.ne_zero hh.symm
  have hh := (MvPolynomial.aeval p).toRingHom.map_det M
  have heq : (MvPolynomial.aeval (R:=F) p).toRingHom.mapMatrix M =
      diagonal p-(algebraMap F L).mapMatrix W := evaluate_residual p W
  rw [heq] at hh
  rw [←hh]
  change (MvPolynomial.aeval (R:=F) p) M.det≠0
  exact fun hz => hM (algebraicIndependent_iff.mp hp _ hz)

/-- Every independent subset of the diagonal readings gives a lower bound
for the rank, even if all readings outside that subset are dependent. -/
theorem independent_diagonal_rank {J : Type*} [Fintype J] [DecidableEq J]
    (j : J ↪ I) (p : I → L) (hp : AlgebraicIndependent F (p ∘ j))
    (W : Matrix I I F) :
    Fintype.card J ≤ (diagonal p - (algebraMap F L).mapMatrix W).rank := by
  let M := diagonal p - (algebraMap F L).mapMatrix W
  have heq : M.submatrix j j=diagonal (p ∘ j) - (algebraMap F L).mapMatrix (W.submatrix j j) := by
    ext u v
    by_cases h : u=v
    · subst v
      simp [M]
    · simp [M,h,j.injective.ne h]
  have hu : IsUnit (M.submatrix j j).det := by
    rw [heq,isUnit_iff_ne_zero]
    exact independent_diagonal_det _ hp _
  exact ((M.submatrix j j).rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu)).symm.le.trans
    (M.rank_submatrix_le j j)

#print axioms independent_diagonal_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
