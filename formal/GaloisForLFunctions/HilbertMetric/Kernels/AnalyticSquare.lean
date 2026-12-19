import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticMatrices

/-!
# Dividing a real analytic positive matrix by a square

A matrix vanishing at zero is divisible by the parameter. If its
values are symmetric and positive semidefinite on both sides, each
quadratic form of its first divided difference vanishes at zero,
so the quotient is divisible by the parameter once more.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

omit [Fintype ι] [DecidableEq ι] in
theorem symmetry (g : Entries G) (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), (G t)ᵀ = G t) :
    (G 0)ᵀ = G 0 := by
  apply Matrix.ext
  intro i j
  exact tendsto_nhds_unique_of_eventuallyEq
    ((g j i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((g i j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h.mono fun _ ht => congrArg (fun A : Matrix ι ι ℝ => A i j) ht)

omit [Fintype ι] [DecidableEq ι] in
theorem unscale {A : Matrix ι ι ℝ} {t : ℝ} (ht : t ≠ 0)
    (he : (t • A)ᵀ = t • A) : Aᵀ = A := by
  rw [transpose_smul] at he
  exact Matrix.ext fun i j => mul_left_cancel₀ ht (congrArg (fun M : Matrix ι ι ℝ => M i j) he)

omit [DecidableEq ι] in
theorem nonnegative_zero (g : Entries G) (h : Nonnegative G) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (G 0 *ᵥ v) :=
  ge_of_tendsto ((g.quadratic v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h.mono fun _ ht => ht.2 v)

theorem vanish (g : Entries G) (h : Nonnegative G) (hz : G 0 = 0) :
    difference G 0 = 0 := by
  have hs : (difference G 0)ᵀ = difference G 0 := by
    apply symmetry g.difference
    filter_upwards [self_mem_nhdsWithin,h] with t ht hp
    exact unscale (show t ≠ 0 from ht) (by rw [divide hz];exact hp.1)
  have he (x : ι → ℝ) : x ⬝ᵥ (difference G 0 *ᵥ x) = 0 := by
    apply linear_zero (g.difference.quadratic x).continuousAt
    filter_upwards [h] with t hp
    rw [← smul_eq_mul,← dotProduct_smul,← smul_mulVec,divide hz]
    exact hp.2 x
  ext i j
  have e := he (Pi.single i 1 + Pi.single j 1)
  have hi := he (Pi.single i 1)
  have hj := he (Pi.single j 1)
  have hji : difference G 0 j i = difference G 0 i j :=
    congrArg (fun M : Matrix ι ι ℝ => M i j) hs
  simp only [mulVec_add,mulVec_single_one,add_dotProduct,dotProduct_add,single_dotProduct,
    one_mul,col_apply] at hi hj e
  rw [Matrix.zero_apply]
  linarith only [hi,hj,hji,e]

theorem divide_twice (g : Entries G) (h : Nonnegative G) (hz : G 0 = 0) :
    ∃ H, Entries H ∧ Nonnegative H ∧ ∀ t : ℝ, t^2 • H t = G t := by
  let H := difference (difference G)
  have e (t : ℝ) : t^2 • H t = G t := by
    dsimp only [H]
    rw [sq,mul_smul,divide (vanish g h hz),divide hz]
  refine ⟨H,g.difference.difference,?_,e⟩
  filter_upwards [self_mem_nhdsWithin,h] with t ht hp
  have hp' := sq_pos_of_ne_zero (show t ≠ 0 from ht)
  refine ⟨unscale hp'.ne' (by rw [e];exact hp.1),fun x => ?_⟩
  have he := hp.2 x
  rw [← e,smul_mulVec,dotProduct_smul,smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he hp'

end LocalGram

end
end HilbertMetric.PolynomialFrame
