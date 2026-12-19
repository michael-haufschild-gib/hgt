import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticSquare
import GaloisForLFunctions.HilbertMetric.Kernels.LinearMetric

/-!
# Dividing the missing directions

For a positive analytic germ with singular value at zero, compress
against the orthogonal complement of the initial image. After analytic
division by a square, the original matrix is recovered by congruence
with one normalized projection step. The determinant loses twice the
codimension of the initial image.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

omit [Fintype ι] [DecidableEq ι] in
theorem ext_ne (g : Entries G) (h : Entries H) (e : ∀ t : ℝ, t ≠ 0 → G t = H t) :
    G = H := by
  funext t
  by_cases ht : t = 0
  · subst t
    ext i j
    have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), G t i j = H t i j := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [e t ht]
    exact tendsto_nhds_unique_of_eventuallyEq
      ((g i j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((h i j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
  exact e _ ht

def first (G : Path ι) : Direction ι := LinearMap.range (G 0).mulVecLin

def missing (G : Path ι) := finrank ℝ ((ι → ℝ) ⧸ first G)

theorem missing_pos (hz : (G 0).det = 0) : 0 < missing G := by
  by_contra! hn
  have he := (first G).finrank_quotient_add_finrank
  rw [show finrank ℝ ((ι → ℝ) ⧸ first G) = 0 from Nat.eq_zero_of_le_zero hn,zero_add] at he
  have ht := Submodule.eq_top_of_finrank_eq he
  have hs : Function.Surjective (G 0).mulVec := by
    intro x
    have hx : x ∈ first G := ht.symm ▸ Submodule.mem_top
    exact hx
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hs)).ne_zero hz

theorem first_zero (G : Path ι) : atScale 0 (back (first G)) * G 0 = 0 := by
  have h := at_initial (constant (G 0))
  rwa [initial,constant_scale] at h

theorem step_based (W : Direction ι) : Based (step W) := by
  constructor
  · rw [step_scale,one_smul,add_sub_cancel]
  intro t ht
  rw [← scale_transpose (step _),step_symm,reciprocal_step _ ht]

theorem lower (g : Entries G) (hp : Nonnegative G) :
    ∃ H, Entries H ∧ Nonnegative H ∧
      ∀ t : ℝ, G t = atScale t (step (first G)) * H t * atScale t (step (first G)) := by
  let W := first G
  let B := evals (back W)
  have hb := entries (back W)
  have hs (t : ℝ) : (B t)ᵀ = B t := by
    rw [show B t = atScale t (back W) from rfl,← scale_transpose,back_symm]
  have hq : Nonnegative (fun t => B t * G t * B t) := by
    simpa only [hs] using hp.congruence B
  have hz : B 0 * G 0 * B 0 = 0 := by rw [show B 0 * G 0 = 0 from first_zero G,zero_mul]
  obtain ⟨H,h,hh,e⟩ := divide_twice ((hb.mul g).mul hb) hq hz
  refine ⟨H,h,hh,?_⟩
  have he : G = fun t => atScale t (step W) * H t * atScale t (step W) := by
    apply ext_ne g (((entries (step W)).mul h).mul (entries (step W)))
    intro t ht
    have hu : atScale t (step W) * B t = t • (1:Matrix ι ι ℝ) := by
      change atScale t (step W) * atScale t (back W) = _
      rw [← scale_mul,inverse_right,scale_smul,eval_X,scale_one]
    have hv : B t * atScale t (step W) = t • (1:Matrix ι ι ℝ) := by
      change atScale t (back W) * atScale t (step W) = _
      rw [← scale_mul,inverse_left,scale_smul,eval_X,scale_one]
    have ee := congrArg (fun A => atScale t (step W) * A * atScale t (step W)) (e t)
    change atScale t (step W) * (t^2 • H t) * atScale t (step W) =
      atScale t (step W) * (B t * G t * B t) * atScale t (step W) at ee
    rw [mul_smul_comm,smul_mul_assoc,← Matrix.mul_assoc (atScale t (step W)) (B t * G t),
      ← Matrix.mul_assoc (atScale t (step W)) (B t),hu,Matrix.mul_assoc _ (B t),hv,
      smul_mul_assoc,one_mul,mul_smul_comm,mul_one,← mul_smul,← sq] at ee
    exact Matrix.ext fun i j => mul_left_cancel₀ (pow_ne_zero 2 ht)
      (congrArg (fun A : Matrix ι ι ℝ => A i j) ee.symm)
  exact fun t => congrFun he t

end LocalGram

end
end HilbertMetric.PolynomialFrame
