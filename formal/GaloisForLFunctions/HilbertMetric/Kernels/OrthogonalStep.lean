import GaloisForLFunctions.HilbertMetric.Kernels.BranchPolynomials
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One orthogonal projection and one shift

For a subspace W of the values on finitely many labels let P be the
Euclidean orthogonal projector. The matrix P + X(1-P) acts injectively
on polynomial vectors, with image exactly the vectors whose value at
zero belongs to W. Reversing its two coefficients gives a polynomial
inverse up to a single common shift.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

abbrev PolyMatrix (ι κ : Type*) := Matrix ι κ ℝ[X]
abbrev Direction (ι : Type*) := Submodule ℝ (ι → ℝ)


def readAt (t : ℝ) : VectorPolys ι →ₗ[ℝ] (ι → ℝ) where
  toFun v i := eval t (v i)
  map_add' x y := funext fun _ => eval_add
  map_smul' a v := by
    funext i
    change eval t (a • v i) = a * eval t (v i)
    rw [Polynomial.smul_eq_C_mul,eval_mul,eval_C]

theorem read_onto (t : ℝ) : Function.Surjective (readAt (ι := ι) t) :=
  fun v => ⟨C ∘ v,funext fun _ => eval_C⟩

theorem read_zero (v : VectorPolys ι) :
    readAt 0 v = 0 ↔ ∃ w : VectorPolys ι, v = (X:ℝ[X]) • w := by
  constructor
  · intro h
    have hd (i : ι) : X ∣ v i := X_dvd_iff.mpr
      ((coeff_zero_eq_eval_zero _).trans (congrFun h i))
    choose w hw using hd
    exact ⟨w,funext hw⟩
  · rintro ⟨w,rfl⟩
    funext i
    change eval 0 (X * w i) = 0
    rw [eval_mul,eval_X,zero_mul]

theorem cancel_X {v w : VectorPolys ι} (e : (X : ℝ[X]) • v = (X:ℝ[X]) • w) : v = w :=
  funext fun i => mul_left_cancel₀ (X_ne_zero (R:=ℝ)) (congrFun e i)

def atScale (t : ℝ) (M : PolyMatrix ι κ) := M.map (evalRingHom t)

variable [Fintype ι]

theorem read_mulVec (t : ℝ) (M : PolyMatrix κ ι) (x : VectorPolys ι) :
    readAt t (M *ᵥ x) = atScale t M *ᵥ readAt t x :=
  funext fun i => (evalRingHom t).map_mulVec M x i

variable [DecidableEq ι]

def plane (W : Direction ι) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  W.comap (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

def projector (W : Direction ι) : Matrix ι ι ℝ :=
  (Matrix.toLpLin 2 2).symm (plane W).starProjection.toLinearMap

theorem proj_as (W : Direction ι) (x : ι → ℝ) :
    WithLp.toLp 2 (projector W *ᵥ x) = (plane W).starProjection (WithLp.toLp 2 x) := by
  have h := LinearMap.congr_fun ((Matrix.toLpLin 2 2).apply_symm_apply
    (plane W).starProjection.toLinearMap) (WithLp.toLp 2 x)
  rw [Matrix.toLpLin_apply] at h
  exact h

theorem proj_in (W : Direction ι) (x : ι → ℝ) : projector W *ᵥ x ∈ W := by
  change WithLp.toLp 2 (projector W *ᵥ x) ∈ plane W
  rw [proj_as]
  exact Submodule.starProjection_apply_mem _ _

theorem proj_eq (W : Direction ι) {x : ι → ℝ} (hx : x ∈ W) :
    projector W *ᵥ x = x := by
  have he : WithLp.toLp 2 x ∈ plane W := hx
  exact congrArg WithLp.ofLp
    ((proj_as W x).trans (Submodule.starProjection_eq_self_iff.mpr he))

theorem proj_idem (W : Direction ι) : projector W * projector W = projector W := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec]
  exact proj_eq W (proj_in _ _)

theorem proj_dot (W : Direction ι) (x y : ι → ℝ) :
    x ⬝ᵥ (projector W *ᵥ y) = (projector W *ᵥ x) ⬝ᵥ y := by
  have h := (plane W).starProjection_isSymmetric (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  change inner ℝ ((plane W).starProjection (WithLp.toLp 2 y)) (WithLp.toLp 2 x) =
    inner ℝ (WithLp.toLp 2 y) ((plane W).starProjection (WithLp.toLp 2 x)) at h
  rw [← proj_as,← proj_as] at h
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,star_trivial] using h

theorem symmetric (W : Direction ι) : (projector W)ᵀ = projector W := by
  ext i j
  have h := proj_dot W (Pi.single i 1) (Pi.single j 1)
  rw [single_dotProduct,dotProduct_single,mulVec_single_one,mulVec_single_one,one_mul,mul_one] at h
  exact h.symm

def fixed (W : Direction ι) : PolyMatrix ι ι := (projector W).map C

theorem fixed_idem (W : Direction ι) : fixed W * fixed W = fixed W := by
  unfold fixed
  rw [← Matrix.map_mul,proj_idem]

def step (W : Direction ι) : PolyMatrix ι ι :=
  fixed W + (X:ℝ[X]) • (1 - fixed W)

def back (W : Direction ι) : PolyMatrix ι ι :=
  1 - fixed W + (X:ℝ[X]) • fixed W

theorem inverse_left (W : Direction ι) : back W * step W = (X:ℝ[X]) • (1:PolyMatrix ι ι) := by
  rw [back,step,add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,sub_mul,one_mul,sub_mul,one_mul,mul_sub,mul_one,fixed_idem,
    sub_self,sub_zero,smul_zero,smul_zero,zero_add,add_zero,← smul_add,sub_add_cancel]

theorem inverse_right (W : Direction ι) : step W * back W = (X:ℝ[X]) • (1:PolyMatrix ι ι) := by
  rw [step,back,add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,mul_sub,mul_one,sub_mul,one_mul,sub_mul,one_mul,mul_sub,mul_one,fixed_idem,
    sub_self,sub_zero,smul_zero,smul_zero,zero_add,add_zero,← smul_add,add_sub_cancel]

theorem step_injective (W : Direction ι) : Function.Injective (step W).mulVec := by
  intro x y h
  have he := congrArg (back W).mulVec h
  rw [mulVec_mulVec,mulVec_mulVec,inverse_left,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at he
  exact cancel_X he

theorem step_scale (W : Direction ι) (t : ℝ) :
    atScale t (step W) = projector W + t • (1 - projector W) := by
  ext i j
  simp only [atScale,Matrix.map_apply,step,fixed,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,Matrix.one_apply,smul_eq_mul]
  change eval t (C _ + X * ((if i = j then 1 else 0) - C _)) = _
  rw [eval_add,eval_mul,eval_sub,eval_X,eval_C]
  split <;> simp

theorem back_scale (W : Direction ι) (t : ℝ) :
    atScale t (back W) = 1 - projector W + t • projector W := by
  ext i j
  simp only [atScale,Matrix.map_apply,back,fixed,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,Matrix.one_apply,smul_eq_mul]
  change eval t ((if i = j then 1 else 0) - C _ + X * C _) = _
  rw [eval_add,eval_mul,eval_sub,eval_X,eval_C]
  split <;> simp

theorem step_read (W : Direction ι) (x : VectorPolys ι) :
    readAt 0 (step W *ᵥ x) = projector W *ᵥ readAt 0 x := by
  rw [read_mulVec,step_scale,zero_smul,add_zero]

theorem step_range (W : Direction ι) (x : VectorPolys ι) :
    (∃ y, step W *ᵥ y = x) ↔ readAt 0 x ∈ W := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [step_read]
    exact proj_in _ _
  · intro h
    have hz : readAt 0 (back W *ᵥ x) = 0 := by
      rw [read_mulVec,back_scale,zero_smul,add_zero,sub_mulVec,one_mulVec,proj_eq W h,sub_self]
    obtain ⟨y,hy⟩ := (read_zero _).mp hz
    refine ⟨y,cancel_X ?_⟩
    rw [← mulVec_smul,← hy,mulVec_mulVec,inverse_right,smul_mulVec,one_mulVec]

end
end HilbertMetric.PolynomialFrame
