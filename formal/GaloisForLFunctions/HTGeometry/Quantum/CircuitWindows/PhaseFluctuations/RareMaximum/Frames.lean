import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Corners

/-! # Compression to the two halves of an orthonormal family -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def wing (U : Matrix I (Bool × J) ℂ) (b : Bool) : Matrix I J ℂ :=
  U.submatrix id (fun j => (b,j))

variable {U : Matrix I (Bool × J) ℂ}

omit [DecidableEq I] [Fintype J] in
theorem wing_gram (hU : Uᴴ*U=1) (b : Bool) : (wing U b)ᴴ * wing U b=1 := by
  rw [wing,conjTranspose_submatrix,←Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hU]
  exact Matrix.submatrix_one _ fun _ _ h => (Prod.mk.inj h).2

omit [DecidableEq I] [Fintype J] in
theorem wing_cross (hU : Uᴴ*U=1) : (wing U false)ᴴ * wing U true=0 := by
  rw [wing,wing,conjTranspose_submatrix,←Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hU]
  ext i j
  exact Matrix.one_apply_ne (by simp : (false,i) ≠ (true,j))

omit [DecidableEq I] in
theorem wing_proj (hU : Uᴴ*U=1) : IsStarProjection (U*Uᴴ) := by
  rw [isStarProjection_iff',star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  refine ⟨?_,rfl⟩
  rw [Matrix.mul_assoc,←Matrix.mul_assoc Uᴴ U _,hU,Matrix.one_mul]

omit [DecidableEq I] in
theorem wing_range (hU : Uᴴ*U=1) (b : Bool) : (U*Uᴴ)*wing U b=wing U b := by
  have h : (U*Uᴴ)*U=U := by rw [Matrix.mul_assoc,hU,Matrix.mul_one]
  have h₁ : (U*Uᴴ).submatrix id id = U*Uᴴ := rfl
  rw [wing,←h₁,←Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,h]

/-- Compression to an isometric range is controlled by its small Gram matrix. -/
theorem proj_bound [Nonempty J] (hU : Uᴴ*U=1) (D : Matrix I I ℂ) :
    ‖(U*Uᴴ)*D*(U*Uᴴ)‖ ≤ ‖Uᴴ*D*U‖ := by
  have h := sandwich (column_norm hU)
    ((l2_opNorm_conjTranspose U).trans_le (column_norm hU)) (Uᴴ*D*U)
  simpa only [Matrix.mul_assoc] using h

#print axioms wing_cross
#print axioms wing_range
#print axioms proj_bound
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
