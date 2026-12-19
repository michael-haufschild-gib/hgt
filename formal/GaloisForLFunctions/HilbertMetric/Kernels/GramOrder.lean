import GaloisForLFunctions.HilbertMetric.Kernels.BoundedGains
import Mathlib.Analysis.Matrix.PosDef
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.OverlapIdeals
import Mathlib.Algebra.Order.Star.Real

/-!
# Orders of Gram determinants

Two polynomial frames generating the same family differ by a matrix
with a polynomial right inverse when the reference frame is a basis.
The residual Gram determinant is therefore positive even at zero.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [Fintype κ]

/-- Two polynomial matrices representing the same family divide each other
on the right. A square one of nonzero determinant is a basis. -/
theorem divides [DecidableEq κ] {M : PolyMatrix ι ι} {B : PolyMatrix ι κ}
    {L : Family ι} (hm : Represents M L) (hb : Represents B L) :
    ∃ C, M * C = B := by
  apply (solve_columns _ _).mpr
  intro j
  exact (hm _).mp ((hb _).mpr ⟨_,mulVec_single_one B j⟩)

variable [DecidableEq ι]

theorem cancel_matrix {M P Q : PolyMatrix ι ι} (hd : M.det ≠ 0) (he : M*P = M*Q) :
    P = Q := by
  have h := congrArg (M.adjugate * ·) he
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,smul_mul_assoc,
    one_mul,one_mul] at h
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ hd (congrArg (fun A : PolyMatrix ι ι => A i j) h)

theorem basis_rows {L : Family ι} {M : PolyMatrix ι ι} {B : PolyMatrix ι κ}
    (hm : Represents M L) (hb : Represents B L) (hd : M.det ≠ 0) :
    ∃ C : PolyMatrix ι κ, ∃ D : PolyMatrix κ ι, M * C = B ∧ C * D = 1 := by
  classical
  obtain ⟨C,hc⟩ := divides hm hb
  obtain ⟨D,hd'⟩ : ∃ D, B * D = M := by
    apply (solve_columns _ _).mpr
    exact fun j => (hb _).mp (cols_mem hm j)
  exact ⟨C,D,hc,cancel_matrix hd (by rw [← Matrix.mul_assoc,hc,hd',mul_one])⟩

def gram (M : PolyMatrix ι κ) := M * Mᵀ

omit [Fintype ι] [DecidableEq ι] in
theorem gram_scale (M : PolyMatrix ι κ) (t : ℝ) :
    atScale t (gram M) = atScale t M * (atScale t M)ᵀ := by
  unfold gram atScale
  rw [Matrix.map_mul,Matrix.transpose_map]

theorem residual_pos {C : PolyMatrix ι κ} {D : PolyMatrix κ ι} (hd : C * D = 1) (t : ℝ) :
    0 < eval t (gram C).det := by
  have he : atScale t C * atScale t D = 1 := by
    unfold atScale
    rw [← Matrix.map_mul,hd,Matrix.map_one _ (map_zero _) (map_one _)]
  have hi : Function.Injective (atScale t C).vecMul := by
    intro x y h
    have hx := congrArg (fun z => z ᵥ* atScale t D) h
    rw [vecMul_vecMul,vecMul_vecMul,he,vecMul_one,vecMul_one] at hx
    exact hx
  rw [det_at,gram_scale,← conjTranspose_eq_transpose_of_trivial]
  classical
  have hg := (Matrix.PosDef.one (n := κ)).mul_mul_conjTranspose_same hi
  rw [Matrix.mul_one] at hg
  exact hg.det_pos

/-- The full Gram determinant has exactly twice the colength as its order.
Extra columns can change the positive residual factor. -/
theorem volume {L : Family ι} (h : Depth N L) {B : PolyMatrix ι κ}
    (hb : Represents B L) :
    ∃ p : ℝ[X], (∀ t, 0 < eval t p) ∧ (gram B).det = X^(2 * loss L) * p := by
  obtain ⟨C,D,hc,hd⟩ := basis_rows (represents h) hb
    (by rw [frame_det h];exact pow_ne_zero _ X_ne_zero)
  refine ⟨(gram C).det,residual_pos hd,?_⟩
  have he : gram B = frame N L * gram C * (frame N L)ᵀ := by
    rw [← hc,gram,transpose_mul,gram,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [he,det_mul,det_mul,det_transpose,frame_det h,two_mul,pow_add,mul_right_comm]

end
end HilbertMetric.PolynomialFrame
