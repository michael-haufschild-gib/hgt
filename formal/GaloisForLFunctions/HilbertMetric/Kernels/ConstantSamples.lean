import GaloisForLFunctions.HilbertMetric.Kernels.LawConstants

/-!
# Directions retaining their entire length

At any single scale strictly inside the unit interval the directions
preserving squared length are precisely the admissible constants. For
a law this is the entire initial plane. Its metric at zero is the
projection onto that plane.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {t : ℝ}

theorem step_row (W : Direction ι) (t : ℝ) (v : ι → ℝ) :
    v ᵥ* atScale t (step W) =
      projector W *ᵥ v + t • (v - projector W *ᵥ v) := by
  rw [← mulVec_transpose,← scale_transpose,step_symm,step_scale,add_mulVec,smul_mulVec,
    sub_mulVec,one_mulVec]

theorem step_deficit (W : Direction ι) (t : ℝ) (v : ι → ℝ) :
    v ⬝ᵥ v - sizeAt (v ᵥ* atScale t (step W))^2 =
      (1-t^2) * sizeAt (v - projector W *ᵥ v)^2 := by
  have he := proj_dot W v (projector W *ᵥ v)
  have hf := proj_dot W (projector W *ᵥ v) v
  rw [proj_eq _ (proj_in _ _)] at he hf
  rw [size_sq_real,size_sq_real,step_row]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    sub_dotProduct,dotProduct_sub,he,← hf]
  ring

theorem equality_at_step (W : Direction ι) (ht : |t| < 1) (v : ι → ℝ)
    (h : v ⬝ᵥ v ≤ sizeAt (v ᵥ* atScale t (step W))^2) : v ∈ W := by
  have hz : sizeAt (v - projector W *ᵥ v)^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr ht))
    rw [← step_deficit]
    exact sub_nonpos.mpr h
  have he := le_antisymm hz (sq_nonneg _)
  rw [size_sq_real,dotProduct_self_eq_zero,sub_eq_zero] at he
  rw [he]
  exact proj_in _ _

theorem metric_constant (h : Depth N L) {v : ι → ℝ} (hv : C ∘ v ∈ L) (t : ℝ) :
    atScale t (metric N L) *ᵥ v = v := by
  have he := congrArg (readAt t) ((metric_fixed h v).mpr hv)
  have hc : readAt t (C ∘ v) = v := funext fun _ => eval_C
  rwa [read_mulVec,hc] at he

/-- A single nontrivial contraction of the parameter detects all
admissible constants. -/
theorem full_length (h : Depth N L) (ht : |t| < 1) (v : ι → ℝ) :
    form (metric N L) t v = v ⬝ᵥ v ↔ C ∘ v ∈ L := by
  refine ⟨?_,fun hv => by rw [form,metric_constant h hv]⟩
  induction N generalizing L with
  | zero => rw [h.zero]; exact fun _ => trivial
  | succ n ih =>
    intro he
    have hm : form (metric n (peel L)) t (v ᵥ* atScale t (step (value L))) = v ⬝ᵥ v := by
      rw [metric,gram_form,vecMul_vecMul,← scale_mul,← frame,← gram_form]
      exact he
    have hv : v ∈ value L := by
      apply equality_at_step _ ht
      rw [size_sq_real,← hm]
      exact scale_contracts _ _ ht.le _
    have hf : v ᵥ* atScale t (step (value L)) = v := by
      rw [step_row,proj_eq _ hv,sub_self,smul_zero,add_zero]
    rw [hf] at hm
    have hh := (in_peel _ _).mp (ih h.peel_depth hm)
    rwa [constant_step hv] at hh

theorem value_at_zero (h : Depth N L) (hc : HasConstants L) :
    atScale 0 (metric N L) = projector (value L) := by
  have he : atScale 0 (metric N L) * projector (value L) = projector (value L) := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    exact metric_constant h (hc _ (proj_in _ _)) 0
  have hv : projector (value L) * atScale 0 (metric N L) = atScale 0 (metric N L) := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    apply proj_eq
    rw [← metric_initial h]
    exact ⟨x,rfl⟩
  have hs : (metric N L)ᵀ = metric N L := sym_gram _
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,symmetric,← scale_transpose,hs,hv] at ht
  exact ht

end
end HilbertMetric.PolynomialFrame
