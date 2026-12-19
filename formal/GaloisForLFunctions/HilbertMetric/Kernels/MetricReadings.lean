import GaloisForLFunctions.HilbertMetric.Kernels.MetricClassification

/-!
# Reading a polynomial family from its metric

x is feasible exactly when its rank-one Gram matrix is bounded
above by some multiple of the metric. This gives an inverse to the
geometric description without extracting any projection planes.
The same test with several columns gives all polynomial operations.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open Filter Topology
variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem sum_squares (x : ι → ℝ) : sizeAt x ^ 2 = ∑ i, (x i)^2 := by
  rw [size_sq_real,dotProduct]
  simp only [sq]

theorem linear_bound (M : Matrix ι κ ℝ) (v : ι → ℝ) :
    sizeAt (v ᵥ* M)^2 ≤ (∑ j, ∑ i, (M i j)^2) * sizeAt v^2 := by
  rw [sum_squares,sum_squares,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (M.col j)

theorem matrix_bound (S : PolyMatrix ι κ) :
    ∃ c : ℝ, ∀ t : ℝ, |t| ≤ 1 → ∀ v,
      sizeAt (v ᵥ* atScale t S)^2 ≤ c^2 * sizeAt v^2 := by
  let f (t : ℝ) := ∑ j, ∑ i, (eval t (S i j))^2
  have hc : Continuous f := continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun i _ => (S i j).continuous.pow _
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨Real.sqrt |C|,fun t ht v => (linear_bound _ _).trans ?_⟩
  rw [Real.sq_sqrt (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    ((show f t ≤ C from hC ⟨t,abs_le.mp ht,rfl⟩).trans (le_abs_self _)) (sq_nonneg _)

theorem gram_division (A : PolyMatrix ι ι) (S : PolyMatrix ι κ) :
    ∃ c, Below (gram (A*S)) (gram A) c := by
  obtain ⟨c,hc⟩ := matrix_bound S
  refine ⟨c,fun t ht v => ?_⟩
  rw [gram_form,gram_form,scale_mul,← vecMul_vecMul]
  exact hc t ht _

variable [DecidableEq ι] {L : Family ι}

theorem column_test (h : Depth N L) (B : PolyMatrix ι κ) :
    (∃ c, Below (gram B) (metric N L) c) ↔ ∀ j, B.col j ∈ L := by
  constructor
  · rintro ⟨c,hc⟩ j
    exact (represents h _).mpr ((solve_columns _ _).mp (divide_of_below (frame_det h) hc) j)
  · intro hb
    obtain ⟨S,rfl⟩ := (solve_columns (frame N L) B).mpr fun j => (represents h _).mp (hb j)
    exact gram_division _ _

omit [Fintype κ] in
/-- Test one vector of polynomials by the squared values of its
scalar combinations. -/
theorem member (h : Depth N L) (b : VectorPolys ι) :
    b ∈ L ↔ ∃ c : ℝ, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ι → ℝ,
       (x ⬝ᵥ readAt t b)^2 ≤ c^2 * form (metric N L) t x := by
  let B : PolyMatrix ι Unit := Matrix.of fun i _ => b i
  have he (t : ℝ) (x : ι → ℝ) : form (gram B) t x = (x ⬝ᵥ readAt t b)^2 := by
    rw [gram_form,sum_squares,Fintype.sum_unique]
    rfl
  have hc : b ∈ L ↔ ∀ j, B.col j ∈ L := ⟨fun hb _ => hb,fun hb => hb ()⟩
  rw [hc,← column_test h]
  simp only [Below,he]

variable [DecidableEq κ] {U : Family κ} {n : ℕ}

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
theorem image_gram (R : PolyMatrix ι κ) (B : PolyMatrix κ κ) :
    gram (R*B) = R * gram B * Rᵀ := by
  rw [gram,gram,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

/-- A polynomial matrix sends every input reading to an output reading
exactly when its metric cost stays bounded. -/
theorem operator_test (h : Depth N L) (k : Depth n U) (R : PolyMatrix ι κ) :
    (∃ c, Below (R * metric n U * Rᵀ) (metric N L) c) ↔ ∀ v ∈ U, R *ᵥ v ∈ L := by
  rw [metric,← image_gram,column_test h]
  constructor
  · intro hc v hv
    obtain ⟨w,rfl⟩ := (represents k _).mp hv
    obtain ⟨S,hs⟩ := (solve_columns (frame N L) (R * frame n U)).mpr
      fun j => (represents h _).mp (hc j)
    rw [mulVec_mulVec,← hs,← mulVec_mulVec]
    exact (represents h _).mpr ⟨_,rfl⟩
  · exact fun hr j => hr _ (cols_mem (represents k) j)

end
end HilbertMetric.PolynomialFrame
