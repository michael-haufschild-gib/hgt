import GaloisForLFunctions.HilbertMetric.Kernels.TurningPlane

/-!
# Projection of the leading profile

For a centered orthogonal correction w the last projection sends v to
a positive multiple of v+w if v is nonzero. Thus a nonzero correction
changes the plane and forces noncommuting projections.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Bend

variable [Fintype ι] [DecidableEq ι] {v w : ι → ℝ}

/-- Squared fraction of the original length retained on the last plane. -/
def fraction (v w : ι → ℝ) := (v ⬝ᵥ v) / (v ⬝ᵥ v + w ⬝ᵥ w)

omit [DecidableEq ι] in
theorem positive_self {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hn : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.mp h)
  exact lt_of_le_of_ne (by rw [← size_sq_real];exact sq_nonneg _) hn.symm

omit [DecidableEq ι] in
theorem denominator (hv : v ≠ 0) (w : ι → ℝ) :
    0 < v ⬝ᵥ v + w ⬝ᵥ w :=
  add_pos_of_pos_of_nonneg (positive_self hv) (by rw [← size_sq_real];exact sq_nonneg _)

omit [DecidableEq ι] in
theorem fraction_pos (hv : v ≠ 0) (w : ι → ℝ) : 0 < fraction v w :=
  div_pos (positive_self hv) (denominator hv _)

theorem last_project (h : Normal v w) (hv : v ≠ 0) :
    projector (last v w) *ᵥ v = fraction v w • (v+w) := by
  let q := fraction v w
  have ho : (v+w) ⬝ᵥ (v - q • (v+w)) = 0 := by
    have he : q * (v ⬝ᵥ v + w ⬝ᵥ w) = v ⬝ᵥ v := div_mul_cancel₀ _ (denominator hv _).ne'
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_add,add_dotProduct,add_dotProduct,
      dotProduct_comm w v,h.2.2,zero_add,add_zero,he,sub_self]
  have he : projector (last v w) *ᵥ (v - q • (v+w)) = 0 := by
    apply projected_zero
    intro a ha
    obtain ⟨s,t,rfl⟩ := (last_plane h _).mp ha
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,ho,smul_zero,add_zero,dotProduct_sub,
      dotProduct_smul,dotProduct_add,h.1,h.2.1,zero_add,smul_zero,sub_self,smul_zero]
  have hm : q • (v+w) ∈ last v w := (last_plane h _).mpr ⟨0,q,by rw [zero_smul,zero_add]⟩
  rw [mulVec_sub,proj_eq _ hm,sub_eq_zero] at he
  exact he

theorem not_split (h : Normal v w) (hv : v ≠ 0) (hw : w ≠ 0) :
    ¬ Split (family 0 v w) := by
  intro hs
  have hm : v ∈ last v w := ((split_next (depth _ _ _)).mp hs).1 (first_contains v w).1
  have he := (proj_eq _ hm).symm.trans (last_project h hv)
  have hx := congrArg (fun y => w ⬝ᵥ y) he
  have ha : w ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans h.2.2
  change w ⬝ᵥ v = w ⬝ᵥ (fraction v w • (v+w)) at hx
  rw [dotProduct_smul,dotProduct_add,ha,zero_add] at hx
  exact (mul_pos (fraction_pos hv w) (positive_self hw)).ne hx

theorem coupled [Nonempty ι] (h : Normal v w) (hv : v ≠ 0) (hw : w ≠ 0) (d : ℕ) :
    ¬ Split (family d v w) := by
  induction d with
  | zero => exact not_split h hv hw
  | succ n ih =>
    intro hs
    have he := ((split_next (depth _ _ _)).mp hs).2
    rw [peel_family] at he
    exact ih he

end Bend

end
end HilbertMetric.PolynomialFrame
