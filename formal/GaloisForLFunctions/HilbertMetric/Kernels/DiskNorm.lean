import GaloisForLFunctions.HilbertMetric.Kernels.SubfamilyVolumes
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Polynomial matrices on the unit disk

Measure a linear combination of the rows by its Euclidean norm. For
a polynomial matrix the norm on the disk is controlled by the circle.
In particular a polynomial right factor with orthonormal rows on the
circle is contractive at every real scale between −1 and 1.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

/-- Complex evaluation of a real polynomial frame. -/
def atDisk (z : ℂ) (M : PolyMatrix ι κ) := M.map (eval₂RingHom Complex.ofRealHom z)

theorem disk_real (t : ℝ) (M : PolyMatrix ι κ) :
    atDisk t M = (atScale t M).map Complex.ofRealHom := by
  ext i j
  exact eval₂_at_apply Complex.ofRealHom t

def sizeAt {𝕜 : Type*} [RCLike 𝕜] [Fintype κ] (x : κ → 𝕜) :=
  ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 κ)‖

theorem size_sq {𝕜 : Type*} [RCLike 𝕜] [Fintype κ] (x : κ → 𝕜) :
    (↑(sizeAt x) : 𝕜)^2 = x ⬝ᵥ star x := by
  rw [sizeAt,← inner_self_eq_norm_sq_to_K,EuclideanSpace.inner_eq_star_dotProduct]

theorem size_sq_complex [Fintype κ] (x : κ → ℂ) :
    (↑(sizeAt x) : ℂ)^2 = x ⬝ᵥ star x := size_sq x

theorem size_sq_real [Fintype κ] (x : κ → ℝ) :
    sizeAt x ^ 2 = x ⬝ᵥ x := by
  simpa only [star_trivial, RCLike.ofReal_real_eq_id,id_eq] using size_sq x

theorem size_real [Fintype κ] (x : κ → ℝ) :
    sizeAt (Complex.ofRealHom ∘ x) = sizeAt x := by
  unfold sizeAt
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,WithLp.ofLp_toLp,WithLp.ofLp_toLp]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Complex.norm_real (x i)))

variable [Fintype ι] [Fintype κ]

theorem size_row (A : Matrix ι κ ℂ) (u : ι → ℂ) :
    (↑(sizeAt (u ᵥ* A)) : ℂ)^2 = (u ᵥ* (A * Aᴴ)) ⬝ᵥ star u := by
  rw [size_sq_complex,star_vecMul,dotProduct_mulVec,vecMul_vecMul]

theorem size_orthogonal [DecidableEq ι] {A : Matrix ι κ ℂ} (h : A * Aᴴ = 1)
    (u : ι → ℂ) : sizeAt (u ᵥ* A) = sizeAt u := by
  have hsq : ((sizeAt (u ᵥ* A) ^ 2 : ℝ) : ℂ) = ((sizeAt u ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow,Complex.ofReal_pow,size_row,h,vecMul_one,size_sq_complex]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hsq)

theorem differentiable_row (B : PolyMatrix ι κ) (u : ι → ℂ) :
    Differentiable ℂ (fun z => (WithLp.toLp 2 (u ᵥ* atDisk z B) : EuclideanSpace ℂ κ)) := by
  apply (differentiable_piLp 2).mpr
  intro j
  change Differentiable ℂ (fun z => ∑ i, u i * eval₂ Complex.ofRealHom z (B i j))
  apply Differentiable.fun_sum
  intro i _
  simp only [eval₂_eq_eval_map]
  exact (Polynomial.differentiable _).const_mul _

/-- The comparison on complex boundary rows implies the same real
comparison throughout the interval of scales. -/
theorem real_contraction (B : PolyMatrix ι κ) (c : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ u, sizeAt (u ᵥ* atDisk z B) ≤ c * sizeAt u)
    {t : ℝ} (ht : |t| ≤ 1) (x : ι → ℝ) :
    sizeAt (x ᵥ* atScale t B) ≤ c * sizeAt x := by
  let u := Complex.ofRealHom ∘ x
  have he : sizeAt (u ᵥ* atDisk t B) = sizeAt (x ᵥ* atScale t B) := by
    rw [disk_real,← size_real (x ᵥ* atScale t B)]
    exact congrArg sizeAt (funext (Complex.ofRealHom.map_vecMul (atScale t B) x)).symm
  rw [← he,← size_real x]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0:ℂ)) (r := 1))
    (differentiable_row B u).diffContOnCl (z := (t:ℂ))
  · intro z hz
    rw [frontier_ball _ one_ne_zero,Metric.mem_sphere,dist_zero_right] at hz
    exact h z hz u
  · rw [closure_ball _ one_ne_zero,Metric.mem_closedBall,dist_zero_right,Complex.norm_real,
      Real.norm_eq_abs]
    exact ht

def InnerRows [DecidableEq ι] (M : PolyMatrix ι κ) :=
  ∀ z : ℂ, ‖z‖ = 1 → atDisk z M * (atDisk z M)ᴴ = 1

theorem inner_contracts [DecidableEq ι] {M : PolyMatrix ι κ} (h : InnerRows M)
    {t : ℝ} (ht : |t| ≤ 1) (x : ι → ℝ) : sizeAt (x ᵥ* atScale t M) ≤ sizeAt x := by
  have hc := real_contraction M 1 (fun z hz u => le_of_eq
    ((size_orthogonal (h z hz) u).trans (one_mul _).symm)) ht x
  rwa [one_mul] at hc

end
end HilbertMetric.PolynomialFrame
