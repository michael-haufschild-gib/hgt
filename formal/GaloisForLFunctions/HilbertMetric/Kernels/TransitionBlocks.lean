import GaloisForLFunctions.HilbertMetric.Kernels.FrameTransitions

/-!
# The thermal product represented on the frames

For each complex matrix entry use that scalar times the corresponding
transition as a block. Block multiplication gives exactly the normalized
operator product at every real scale. At the singular scale it remains
faithful for families containing the common unit.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
namespace Blocks

variable [Fintype ι] [DecidableEq ι] {A : κ → Family ι} (h : ∀ i, Depth N (A i))

/-- The block transporting the j-th frame to the i-th. -/
def block (t : ℝ) (i j : κ) := atDisk t (transition (h i) (h j))

theorem same (t : ℝ) (i : κ) : block h t i i = 1 := by
  rw [block,transition_self,atDisk,Matrix.map_one _ (map_zero _) (map_one _)]

theorem product (t : ℝ) (i j k : κ) :
    block h t i j * block h t j k = (t:ℂ)^(excess (lags A) i j k) • block h t i k := by
  simp only [block,atDisk,← Matrix.map_mul,transition_mul]
  ext a b
  change eval₂ Complex.ofRealHom (t:ℂ) (X^_ * _) = (t:ℂ)^_ * _
  rw [eval₂_mul,eval₂_pow,eval₂_X]
  rfl

theorem nonzero [Nonempty ι] (t : ℝ) (i j : κ) (hu : (1:VectorPolys ι) ∈ A j) :
    block h t i j ≠ 0 := by
  intro he
  by_cases ht : t = 0
  · subst t
    rw [block,disk_real] at he
    apply transition_ne_zero (h i) (h j) hu
    ext a b
    exact Complex.ofReal_injective (congrArg (fun M : Matrix ι ι ℂ => M a b) he)
  · have hp := product h t i j i
    rw [he,zero_mul,same] at hp
    obtain ⟨a⟩ := ‹Nonempty ι›
    have hn : (t:ℂ)^(excess (lags A) i j i) = 0 := by
      simpa using congrArg (fun M : Matrix ι ι ℂ => M a a) hp.symm
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht) hn

def represent (t : ℝ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ (Matrix ι ι ℂ) where
  toFun B := Matrix.of fun i j => B i j • block h t i j
  map_add' B D := Matrix.ext fun i j => add_smul (B i j) (D i j) (block h t i j)
  map_smul' c B := Matrix.ext fun i j => mul_smul c (B i j) (block h t i j)

theorem faithful [Nonempty ι] (hu : ∀ i, (1:VectorPolys ι) ∈ A i) (t : ℝ) :
    Function.Injective (represent h t) := by
  intro B D e
  apply Matrix.ext
  intro i j
  exact smul_left_injective ℂ (nonzero h t i j (hu j))
    (congrArg (fun M : Matrix κ κ (Matrix ι ι ℂ) => M i j) e)

theorem unit [DecidableEq κ] (t : ℝ) : represent h t 1 = 1 := by
  apply Matrix.ext
  intro i j
  change (1 : Matrix κ κ ℂ) i j • block h t i j = _
  by_cases he : i = j
  · subst j; rw [one_apply_eq,one_smul,same,one_apply_eq]
  · rw [one_apply_ne he,zero_smul,one_apply_ne he]

theorem multiplication [Fintype κ] (t : ℝ) (B D : Matrix κ κ ℂ) :
    represent h t (compose (lags A) t B D) = represent h t B * represent h t D := by
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply]
  change (∑ j, (t:ℂ)^(excess (lags A) i j k) * (B i j * D j k)) • block h t i k =
    ∑ j, (B i j • block h t i j) * (D j k • block h t j k)
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,product,← mul_smul,← mul_smul,mul_comm (B i j * D j k)]

end Blocks

end
end HilbertMetric.PolynomialFrame
