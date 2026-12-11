import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.BoxCapacity
import GaloisForLFunctions.HTGeometry.BorisovGabberVasiuDeterminant

/-! # Plücker coordinates of the simultaneous winding shear -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
open KleinbockMargulis
noncomputable section

/-- Every transverse coordinate gains a multiple of the common winding. -/
def shearVector {k : ℕ} (y : Fin k→ℝ) (v : Fin (k+1)→ℤ) (i : Fin (k+1)) : ℝ :=
  (v i:ℝ)+Fin.cons (α:=fun _ => ℝ) 0 y i*(v 0:ℝ)

private theorem shear_apply {k : ℕ} (y : Fin k→ℝ) (v : Fin (k+1)→ℤ) (i : Fin (k+1)) :
    (unipotentMat y).transpose.mulVec (intToReal v) i=shearVector y v i := by
  induction i using Fin.cases with
  | zero => simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply,unipotentMat,Fin.sum_univ_succ,
      shearVector,intToReal,Fin.succ_ne_zero]
  | succ j => simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply,unipotentMat,Fin.sum_univ_succ,
      shearVector,intToReal,Fin.succ_ne_zero,add_comm,mul_comm]

/-- Axis scaling acts on a minor by the product of its selected axis weights. -/
theorem scaled_plucker {k j : ℕ} (a : ℝ) (w y : Fin k→ℝ) (V : Fin j→Fin (k+1)→ℤ)
    (σ : Fin j→Fin (k+1)) :
    plucker (fun b => (windingLattice a w y).mulVec (intToReal (V b))) σ =
      (∏ b, Fin.cons (α:=fun _ => ℝ) a w (σ b))*plucker (fun b => shearVector y (V b)) σ := by
  let B := Matrix.of fun i b => shearVector y (V i) (σ b)
  have hmat : (Matrix.of fun i b => (windingLattice a w y).mulVec (intToReal (V i)) (σ b)) =
      Matrix.of fun i b => Fin.cons (α:=fun _ => ℝ) a w (σ b)*B i b := by
    ext i b
    simp only [Matrix.of_apply,windingLattice,←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,shear_apply,B]
  rw [plucker,hmat,Matrix.det_mul_row]
  rfl

/-- The shear changes a minor only through minors containing the winding axis.
Two replacements of a column by the winding column have zero determinant. -/
theorem shear_plucker {k j : ℕ} (y : Fin k→ℝ) (V : Fin j→Fin (k+1)→ℤ) (σ : Fin j→Fin (k+1)) :
    plucker (fun i => shearVector y (V i)) σ = ((plucker V σ:ℤ):ℝ) +
      ∑ b, Fin.cons (α:=fun _ => ℝ) 0 y (σ b)*((plucker V (Function.update σ b 0):ℤ):ℝ) := by
  let B := Matrix.of fun b i => (V i (σ b):ℝ)
  let u b := Fin.cons (α:=fun _ => ℝ) 0 y (σ b)
  let v i := (V i 0:ℝ)
  have h (τ : Fin j→Fin (k+1)) : (Matrix.of fun b i => (V i (τ b):ℝ)).det=((plucker V τ:ℤ):ℝ) := by
    rw [←plucker_intToReal,plucker,←Matrix.det_transpose]
    rfl
  have hrow (b : Fin j) : (B.updateRow b v).det=((plucker V (Function.update σ b 0):ℤ):ℝ) := by
    rw [←h]
    congr 1
    ext d i
    by_cases hd : d=b <;> simp [Matrix.updateRow,Function.update_apply,B,v,hd]
  have hmat : (Matrix.of fun i b => shearVector y (V i) (σ b)).transpose=B+vecMulVec u v := by
    ext b i; rfl
  rw [plucker,←Matrix.det_transpose,hmat,bgv_det_add_vecMulVec_rows,h σ]
  simp_rw [hrow]
  rfl

/-- Minors containing the winding coordinate are exactly invariant. -/
theorem pivot_minor {k j : ℕ} (y : Fin k→ℝ) (V : Fin j→Fin (k+1)→ℤ)
    (σ : Fin j→Fin (k+1)) {b : Fin j} (hb : σ b=0) :
    plucker (fun i => shearVector y (V i)) σ=((plucker V σ:ℤ):ℝ) := by
  rw [shear_plucker,add_eq_left]
  apply sum_eq_zero
  intro d _
  by_cases hd : d=b
  · simp [hd,hb]
  · have hz : plucker V (Function.update σ d 0)=0 := by
      apply Matrix.det_zero_of_column_eq hd
      intro i
      change V i ((Function.update σ d 0) d)=V i ((Function.update σ d 0) b)
      simp [Ne.symm hd,hb]
    rw [hz,Int.cast_zero,mul_zero]

#print axioms scaled_plucker
#print axioms pivot_minor
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
