import GaloisForLFunctions.HilbertMetric.Kernels.ProfileResponse

/-!
# An exact inverse from one scale

Given the leading profile v, the response at any one interior scale
recovers the entire normal component w of the next profile. Labelled
distances in that one configuration suffice. The number of labels is
arbitrary.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Bend

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] {v w : ι → ℝ} {t : ℝ}

def excess (G : PolyMatrix ι ι) (t : ℝ) (v : ι → ℝ) :=
  atScale t G *ᵥ v - t^6 • v

def sizeFactor (v w : ι → ℝ) (t : ℝ) := t^4 * (1-t^2) * fraction v w

theorem response_excess (h : Normal v w) (hv : v ≠ 0) (t : ℝ) :
    excess (curve (law v w)) t v = sizeFactor v w t • (v+t • w) := by
  rw [excess,law_metric,response h hv t 2,residual,smul_add,← mul_smul,← mul_smul,
    show (t^2)^2 * t^2 = t^6 by ring,add_sub_cancel_left,sizeFactor]
  exact congrArg (fun a : ℝ => a • (v+t • w)) (by ring)

omit [DecidableEq ι] [Nonempty ι] in
theorem factor_pos (hv : v ≠ 0) (w : ι → ℝ) (ht : 0 < t) (hu : t < 1) :
    0 < sizeFactor v w t := by
  have hn : |t| < 1 := (abs_of_pos ht).trans_lt hu
  exact mul_pos (mul_pos (pow_pos ht _) (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hn)))
    (fraction_pos hv _)

theorem response_inner (h : Normal v w) (hv : v ≠ 0) (t : ℝ) :
    v ⬝ᵥ excess (curve (law v w)) t v = sizeFactor v w t * (v ⬝ᵥ v) := by
  rw [response_excess h hv,dotProduct_smul,dotProduct_add,dotProduct_smul,h.2.2,smul_zero,
    add_zero,smul_eq_mul]

/-- Normalize by the known leading profile. -/
def readCorrection (G : PolyMatrix ι ι) (v : ι → ℝ) (t : ℝ) :=
  t⁻¹ • (((v ⬝ᵥ v) / (v ⬝ᵥ excess G t v)) • excess G t v - v)

theorem recover_normal (h : Normal v w) (hv : v ≠ 0) (ht : 0 < t) (hu : t < 1) :
    readCorrection (curve (law v w)) v t = w := by
  have hx := (positive_self hv).ne'
  have hs := (factor_pos hv w ht hu).ne'
  have he : (v ⬝ᵥ v) / (sizeFactor v w t * (v ⬝ᵥ v)) * sizeFactor v w t = 1 := by
    field_simp
  rw [readCorrection,response_inner h hv,response_excess h hv,← mul_smul,he,one_smul,
    add_sub_cancel_left,inv_smul_smul₀ ht.ne']

theorem one_scale {z : ι → ℝ} (h : Normal v w) (k : Normal v z)
    (hv : v ≠ 0) (ht : 0 < t) (hu : t < 1) :
    (∀ i j, distanceSq (curve (law v w)) t i j = distanceSq (curve (law v z)) t i j) ↔ w = z := by
  refine ⟨?_,by rintro rfl;exact fun _ _ => rfl⟩
  intro he
  have hg : atScale t (curve (law v w)) = atScale t (curve (law v z)) :=
    gram_of_distances (sym_gram _) (sym_gram _) _ (center (diagonal_in _ _) _)
      (center (diagonal_in _ _) _) he
  calc
    w = readCorrection (curve (law v w)) v t := (recover_normal h hv ht hu).symm
    _ = readCorrection (curve (law v z)) v t := by rw [readCorrection,readCorrection,excess,excess,hg]
    _ = z := recover_normal k hv ht hu

end Bend

end
end HilbertMetric.PolynomialFrame
