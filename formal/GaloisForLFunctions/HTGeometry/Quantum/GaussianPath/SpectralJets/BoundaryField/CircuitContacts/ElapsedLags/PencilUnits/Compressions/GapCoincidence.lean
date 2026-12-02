import GaloisForLFunctions.HTGeometry.KroneckerSumSpectrum
import Mathlib.FieldTheory.Separable

/-! # A single discriminant for a coincidence between two compressed gaps -/

open Matrix Polynomial
open scoped Kronecker
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The two independent registers contribute a difference of their
energies. Equal differences in the two spectra are exactly level
collisions of this one Hermitian operator. -/
def gapComparison (A : Matrix I I ℂ) (B : Matrix J J ℂ) (r : ℝ) :=
  kroneckerSum A ((-(r:ℂ)) • B)

theorem gapComparison_charpoly (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : ℝ) :
    (gapComparison A B r).charpoly=∏ p : I×J,
      (X-C ((hA.eigenvalues p.1:ℂ)-(r:ℂ)*(hB.eigenvalues p.2:ℂ))) := by
  let V := (hA.eigenvectorUnitary : Matrix I I ℂ)
  let W := (hB.eigenvectorUnitary : Matrix J J ℂ)
  let E := diagonal (fun i => (hA.eigenvalues i:ℂ))
  let F := diagonal (fun j => -(r:ℂ)*(hB.eigenvalues j:ℂ))
  let T := V ⊗ₖ W
  have hv : V*Vᴴ=1 := eigenvectorUnitary_mul_conjTranspose hA
  have hw : W*Wᴴ=1 := eigenvectorUnitary_mul_conjTranspose hB
  have hv' : Vᴴ*V=1 := (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1
  have hw' : Wᴴ*W=1 := (Unitary.mem_iff.mp hB.eigenvectorUnitary.2).1
  have ht : Tᴴ*T=1 := by
    dsimp only [T]; rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,hv',hw',Matrix.one_kronecker_one]
  have he : V*E*Vᴴ=A := hA.spectral_theorem.symm
  have hf : W*F*Wᴴ=(-(r:ℂ)) • B := by
    have hd : F=(-(r:ℂ)) • diagonal (fun i => (hB.eigenvalues i:ℂ)) := by
      ext i j
      by_cases h : i=j <;> simp [F,h]
    rw [hd,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg _ hB.spectral_theorem.symm
  have hconj : T*kroneckerSum E F*Tᴴ=gapComparison A B r := by
    dsimp only [T,kroneckerSum,gapComparison]
    rw [Matrix.conjTranspose_kronecker,mul_add,add_mul,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
      ←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,mul_one,hw,hv,he,hf]
  rw [←hconj,Matrix.charpoly_mul_comm,←mul_assoc,ht,one_mul]
  dsimp only [E,F]
  rw [kroneckerSum_diagonal,Matrix.charpoly_diagonal]
  simp only [neg_mul,sub_eq_add_neg]

/-- A shared gap at a fixed ratio is a discriminant equation in the
entries of the two matrices. Coincident zero gaps within either
register are detected as well. -/
theorem gapComparison_separable (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : ℝ) :
    (gapComparison A B r).charpoly.Separable ↔
      Function.Injective (fun p : I×J => hA.eigenvalues p.1-r*hB.eigenvalues p.2) := by
  rw [gapComparison_charpoly A B hA hB r,Polynomial.separable_prod_X_sub_C_iff]
  constructor
  · intro h x y hxy
    exact h (by simpa only [Complex.ofReal_sub,Complex.ofReal_mul] using congrArg (fun u : ℝ => (u:ℂ)) hxy)
  · intro h x y hxy
    apply h
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sub,Complex.ofReal_mul] using hxy

#print axioms gapComparison_separable
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
