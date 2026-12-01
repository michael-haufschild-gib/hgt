import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Principal minors of a matrix times a diagonal -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Multiplying by a diagonal weighs each principal minor by the product
of the selected diagonal entries. -/
theorem twisted_minor (A : Mat I) (p : I → ℂ) (S : Finset I) :
    ((A*diagonal p).submatrix (Subtype.val : S → I) Subtype.val).det=
      (A.submatrix (Subtype.val : S → I) Subtype.val).det*∏ i ∈ S, p i := by
  have h : (A*diagonal p).submatrix (Subtype.val : S → I) Subtype.val=
      A.submatrix (Subtype.val : S → I) Subtype.val * diagonal (fun i : S => p i) := by
    ext i j
    simp only [submatrix_apply,Matrix.mul_diagonal]
  rw [h,det_mul,det_diagonal,←prod_attach S p]
  rfl

end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters
