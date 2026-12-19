import GaloisForLFunctions.HilbertMetric.Kernels.LawMetric

/-!
# The exact cost of a fixed linear operation

A real matrix acts on polynomial readings at every scale. If it takes
one family into the other, its operator bound for the moving metrics is
precisely its ordinary Euclidean bound at scale one. Otherwise no finite
bound works even on a set of scales accumulating at zero.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [Fintype κ]

/-- The ordinary Euclidean bound, expressed on row vectors. -/
def Controls (R : Matrix ι κ ℝ) (c : ℝ) :=
  ∀ v : ι → ℝ, sizeAt (v ᵥ* R) ≤ c * sizeAt v

omit [Fintype κ] in
theorem square_parts (v : ι → ℂ) :
    sizeAt v^2 = sizeAt (Complex.re ∘ v)^2 + sizeAt (Complex.im ∘ v)^2 := by
  rw [sizeAt,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,sum_squares,sum_squares,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Function.comp_apply,sq]

theorem Controls.complex {R : Matrix ι κ ℝ} {c : ℝ} (h : Controls R c) (hc : 0 ≤ c)
    (v : ι → ℂ) : sizeAt (v ᵥ* R.map Complex.ofRealHom) ≤ c * sizeAt v := by
  have hr : Complex.re ∘ (v ᵥ* R.map Complex.ofRealHom) = (Complex.re ∘ v) ᵥ* R := by
    funext j
    change (∑ i, v i * (R i j : ℂ)).re = ∑ i, (v i).re * R i j
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hi : Complex.im ∘ (v ᵥ* R.map Complex.ofRealHom) = (Complex.im ∘ v) ᵥ* R := by
    funext j
    change (∑ i, v i * (R i j : ℂ)).im = ∑ i, (v i).im * R i j
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  change sizeAt (v ᵥ* R.map Complex.ofRealHom)^2 ≤ (c * sizeAt v)^2
  rw [square_parts,hr,hi,mul_pow,square_parts,mul_add,← mul_pow,← mul_pow]
  exact add_le_add
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr (h _))
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr (h _))

def constant (R : Matrix ι κ ℝ) : PolyMatrix ι κ := R.map C

omit [Fintype ι] [Fintype κ] in
theorem constant_disk (R : Matrix ι κ ℝ) (z : ℂ) :
    atDisk z (constant R) = R.map Complex.ofRealHom := Matrix.ext fun _ _ => eval₂_C Complex.ofRealHom z

omit [Fintype ι] [Fintype κ] in
theorem constant_scale (R : Matrix ι κ ℝ) (t : ℝ) :
    atScale t (constant R) = R := Matrix.ext fun _ _ => eval_C

def push (R : Matrix ι κ ℝ) (G : PolyMatrix κ κ) := constant R * G * (constant R)ᵀ

variable [DecidableEq ι] [DecidableEq κ]
variable {A : PolyMatrix ι ι} {B : PolyMatrix κ κ} {d n : ℕ}

/-- Before imposing conditions on the input image, it is enough that
its chosen basis is unitary on the circle and normalized at 1. -/
theorem exact_bound (hd : A.det = X^d) (ha : InnerRows A) (hb : InnerRows B)
    (ea : atScale 1 A = 1) (eb : atScale 1 B = 1)
    (R : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Below (push R (gram B)) (gram A) c ↔
      Controls R c ∧ ∃ S, A * S = constant R * B := by
  rw [push,← image_gram]
  constructor
  · intro h
    refine ⟨fun v => ?_,divide_of_below hd h⟩
    have he := h 1 (le_of_eq (abs_one (α := ℝ))) v
    rw [gram_form,gram_form,scale_mul,constant_scale,eb,ea,Matrix.mul_one,vecMul_one,
      ← mul_pow] at he
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp he
  · rintro ⟨hr,hs⟩
    refine below_of_divide ha hc ?_ hs
    intro z hz u
    have he : atDisk z (constant R * B) = atDisk z (constant R) * atDisk z B :=
      Matrix.map_mul
    rw [he,constant_disk,← vecMul_vecMul,size_orthogonal (hb z hz)]
    exact hr.complex hc _

theorem exact_linear {L : Family ι} {U : Family κ} (h : Depth N L) (k : Depth n U)
    (R : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Below (push R (metric n U)) (metric N L) c ↔
      Controls R c ∧ ∀ v ∈ U, constant R *ᵥ v ∈ L := by
  rw [metric,metric,exact_bound (frame_det h) (frame_inner _ _) (frame_inner _ _)
    (frame_one _ _) (frame_one _ _) _ hc]
  apply and_congr_right'
  constructor
  · rintro ⟨S,hs⟩ v hv
    obtain ⟨w,rfl⟩ := (represents k _).mp hv
    rw [mulVec_mulVec,← hs,← mulVec_mulVec]
    exact (represents h _).mpr ⟨_,rfl⟩
  · intro hr
    apply (solve_columns _ _).mpr
    exact fun j => (represents h _).mp (hr _ (cols_mem (represents k) j))

end
end HilbertMetric.PolynomialFrame
