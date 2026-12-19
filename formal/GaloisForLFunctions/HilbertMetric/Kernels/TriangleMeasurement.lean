import GaloisForLFunctions.HilbertMetric.Kernels.TriangleLaw

/-!
# Recovering the coupling from the shape of one triangle

One interior scale suffices. The difference between the squared lengths
of two adjacent sides measures the normal component of the response.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Bend

theorem shape_symm (r t : ℝ) (i j : Label) :
    atScale t (shape r) j i = atScale t (shape r) i j := by
  have he : (atScale t (shape r))ᵀ = atScale t (shape r) := by
    rw [← scale_transpose,show (shape r)ᵀ = shape r from sym_gram _]
  exact congrArg (fun M : Matrix Label Label ℝ => M i j) he

theorem base_value (r t : ℝ) :
    distanceSq (shape r) t 0 2 = lead ⬝ᵥ (atScale t (shape r) *ᵥ lead) := by
  rw [distance_entries (show (shape r)ᵀ = shape r from sym_gram _)]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,lead0,lead1,lead2,shape_symm r t 0 2]
  ring

theorem side_difference (r t : ℝ) :
    distanceSq (shape r) t 1 2 - distanceSq (shape r) t 0 1 =
      normal ⬝ᵥ (atScale t (shape r) *ᵥ lead) := by
  have hs : (shape r)ᵀ = shape r := sym_gram _
  rw [distance_entries hs,distance_entries hs]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,lead0,lead1,lead2,normal0,normal1,normal2,
    shape_symm r t 0 1,shape_symm r t 0 2]
  ring

theorem base_excess (r t : ℝ) :
    distanceSq (shape r) t 0 2 - 2*t^6 = sizeFactor lead (turn r) t * 2 := by
  have he := response_inner (orthogonal r) lead_ne t
  rw [excess,dotProduct_sub,dotProduct_smul,lead_norm,smul_eq_mul,mul_comm (t^6)] at he
  rw [base_value]
  exact he

theorem imbalance (r t : ℝ) :
    distanceSq (shape r) t 1 2 - distanceSq (shape r) t 0 1 =
      sizeFactor lead (turn r) t * (t*r) := by
  have he := congrArg (fun x => normal ⬝ᵥ x) (response_excess (orthogonal r) lead_ne t)
  change normal ⬝ᵥ (atScale t (shape r) *ᵥ lead - t^6 • lead) =
    normal ⬝ᵥ (sizeFactor lead (turn r) t • (lead + t • turn r)) at he
  rw [dotProduct_sub,dotProduct_smul,normal_lead,smul_zero,sub_zero,dotProduct_smul,
    dotProduct_add,normal_lead,dotProduct_smul,normal_turn,zero_add,smul_eq_mul,smul_eq_mul] at he
  rw [side_difference]
  exact he

/-- The argument of each squared distance is a pair of labels. -/
def slope (t : ℝ) (D : Label → Label → ℝ) :=
  2 * (D 1 2 - D 0 1) / (t * (D 0 2 - 2*t^6))

theorem denominator_pos (r : ℝ) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    0 < t * (distanceSq (shape r) t 0 2 - 2*t^6) := by
  rw [base_excess]
  exact mul_pos ht (mul_pos (factor_pos lead_ne _ ht hu) (by norm_num))

theorem measured (r : ℝ) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    slope t (distanceSq (shape r) t) = r := by
  rw [slope,div_eq_iff (denominator_pos r ht hu).ne',imbalance,base_excess]
  ring

theorem coupling (r : ℝ) (hr : r ≠ 0) : ¬ ScaleLaw (shape r) := by
  rw [shape,system,law_metric,scale_law_iff (depth _ _ _)]
  apply coupled (orthogonal r) lead_ne
  intro h
  have he := normal_turn r
  rw [h,dotProduct_zero] at he
  exact hr he.symm

end Triangle

end
end HilbertMetric.PolynomialFrame
