import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Real row frames adapted to an ordered basis -/

open Matrix Finset InnerProductSpace
open scoped RealInnerProductSpace
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {K r : ℕ}

abbrev Square (K : ℕ) := Matrix (Fin K) (Fin K) ℝ

def rows (A : Square K) (i : Fin K) : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (A i)

/-- Orthonormalization in increasing row order. -/
def frame (A : Square K) : Square K :=
  .of fun i j => gramSchmidtNormed ℝ (rows A) i j

def lower (A : Square K) := A * (frame A)ᵀ

theorem independent_rows {A : Square K} (ha : A.det ≠ 0) : LinearIndependent ℝ (rows A) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm
  exact (linearIndependent_rows_of_det_ne_zero ha).map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)

theorem frame_orthogonal {A : Square K} (ha : A.det ≠ 0) :
    frame A * (frame A)ᵀ = 1 := by
  ext i j
  have h := orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal (independent_rows ha)) i j
  simpa only [PiLp.inner_apply,Real.inner_apply,Matrix.mul_apply,transpose_apply,
    frame,of_apply,Matrix.one_apply] using h

theorem lower_frame {A : Square K} (ha : A.det ≠ 0) :
    lower A * frame A = A := by
  rw [lower,Matrix.mul_assoc,mul_eq_one_comm.mp (frame_orthogonal ha),Matrix.mul_one]

theorem lower_zero (A : Square K) {i j : Fin K} (hij : i < j) : lower A i j = 0 := by
  have h : ⟪gramSchmidtNormed ℝ (rows A) j, rows A i⟫ = 0 := by
    rw [gramSchmidtNormed,inner_smul_left,gramSchmidt_inv_triangular ℝ (rows A) hij,mul_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h
  exact h

theorem lower_diag_ne {A : Square K} (ha : A.det ≠ 0) (i : Fin K) :
    lower A i i ≠ 0 := by
  have hn : (lower A).det ≠ 0 := by
    rw [lower,det_mul,det_transpose]
    exact mul_ne_zero ha (det_ne_zero_of_right_inverse (frame_orthogonal ha))
  rw [det_of_lowerTriangular _ (fun _ _ h => lower_zero A h)] at hn
  exact prod_ne_zero_iff.mp hn i (mem_univ _)

/-- The initial square block, retaining row and column order. -/
def corner (h : r ≤ K) (A : Square K) : Square r :=
  A.submatrix (Fin.castLE h) (Fin.castLE h)

theorem det_corner_lower {A : Square K} (ha : A.det ≠ 0) (h : r ≤ K) :
    (corner h (lower A)).det ≠ 0 := by
  have ht : (corner h (lower A)).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact lower_zero A (i := Fin.castLE h i) (j := Fin.castLE h j) hij
  rw [det_of_lowerTriangular _ ht]
  exact prod_ne_zero_iff.mpr fun _ _ => lower_diag_ne ha _

/-- The leading rows of a triangular factor see only the leading rows
of the next matrix. -/
theorem corner_lower_mul (h : r ≤ K) (A B : Square K) :
    corner h (lower A * B) = corner h (lower A) * corner h B := by
  ext i j
  simp only [corner,submatrix_apply,Matrix.mul_apply]
  let e : Fin r ↪ Fin K := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  let f (k : Fin K) := lower A (e i) k * B k (e j)
  have he : ∑ k ∈ univ.map e, f k = ∑ k, f k := by
    apply sum_subset (subset_univ _)
    intro k _ hk
    have hkr : r ≤ k.val := by
      by_contra! hl
      exact hk (mem_map.mpr ⟨⟨k.val,hl⟩,mem_univ _,rfl⟩)
    have hik : e i < k := i.isLt.trans_le hkr
    exact mul_eq_zero_of_left (lower_zero A hik) _
  rw [sum_map] at he
  exact he.symm

#print axioms frame_orthogonal
#print axioms corner_lower_mul
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
