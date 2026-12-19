import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticSquare
import Mathlib.Analysis.Matrix.Order

/-!
# Uniform local comparison of quadratic forms

An analytic matrix with positive definite centre dominates every analytic
matrix of the same size near zero. A tube about the unit sphere gives a
single constant for every direction, including directions varying with scale.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

/-- A common bound for every input, locally away from the centre. -/
def Dominated (G H : Path ι) :=
  ∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ x : ι → ℝ,
    x ⬝ᵥ (G t *ᵥ x) ≤ c^2 * (x ⬝ᵥ (H t *ᵥ x))

omit [DecidableEq ι] in
theorem Dominated.trans {M : Path ι} (e : Dominated G H) (f : Dominated H M) :
    Dominated G M := by
  obtain ⟨c,hc⟩ := e
  obtain ⟨d,hd⟩ := f
  refine ⟨c*d,?_⟩
  filter_upwards [hc,hd] with t h k x
  rw [mul_pow,mul_assoc]
  exact (h x).trans (mul_le_mul_of_nonneg_left (k x) (sq_nonneg _))

omit [DecidableEq ι] in
theorem Dominated.congr (e : Dominated G H) (A : Path ι) :
    Dominated (fun t => A t * G t * (A t)ᵀ) (fun t => A t * H t * (A t)ᵀ) := by
  obtain ⟨c,hc⟩ := e
  refine ⟨c,?_⟩
  filter_upwards [hc] with t h x
  simp only [← mulVec_mulVec,mulVec_transpose]
  rw [dotProduct_mulVec,dotProduct_mulVec x]
  exact h _

theorem positive_centre (g : Entries G) (hp : Nonnegative G) (hz : (G 0).det ≠ 0)
    (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (G 0 *ᵥ x) := by
  have h : (G 0).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun y => ?_⟩
    · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
      exact symmetry g (hp.mono fun _ ht => ht.1)
    rw [star_trivial]
    exact nonnegative_zero g hp y
  refine (nonnegative_zero g hp x).lt_of_ne fun he => hx ?_
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (G 0)).mpr (isUnit_iff_ne_zero.mpr hz))
  apply hi
  rw [mulVec_zero,← h.dotProduct_mulVec_zero_iff,star_trivial]
  exact he.symm

private theorem finite_sum {Z : Type*} [TopologicalSpace Z] {z : Z}
    {f : κ → Z → ℝ} (s : Finset κ) (h : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun q => ∑ i ∈ s, f i q) z :=
  tendsto_finsetSum (a := fun i => f i z) s h

omit [DecidableEq ι] in
theorem quadratic_continuous (g : Entries G) (x : ι → ℝ) :
    ContinuousAt (fun q : (ℝ × ℝ) × (ι → ℝ) => q.2 ⬝ᵥ (G q.1.2 *ᵥ q.2)) ((0,0),x) := by
  have h (i : ι) : Continuous (fun q : (ℝ × ℝ) × (ι → ℝ) => q.2 i) :=
    (continuous_apply i).comp continuous_snd
  have a (i j : ι) : ContinuousAt (fun q : (ℝ × ℝ) × (ι → ℝ) => G q.1.2 i j) ((0,0),x) :=
    ContinuousAt.comp (g := fun t => G t i j) (f := fun q : (ℝ × ℝ) × (ι → ℝ) => q.1.2)
      (x := ((0,0),x)) (g i j).continuousAt continuous_fst.snd.continuousAt
  simp only [mulVec,dotProduct]
  exact finite_sum _ fun i _ => (h i).continuousAt.mul <|
    finite_sum _ fun j _ =>
      (a i j).mul (h j).continuousAt

omit [DecidableEq ι] in
private theorem on_sphere (g : Entries G) (h : Entries H)
    (hp : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (H 0 *ᵥ x)) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : ι → ℝ, ‖x‖ = 1 →
      u^2 * (x ⬝ᵥ (G t *ᵥ x)) < x ⬝ᵥ (H t *ᵥ x) := by
  let W := {q : (ℝ × ℝ) × (ι → ℝ) |
    q.1.1^2 * (q.2 ⬝ᵥ (G q.1.2 *ᵥ q.2)) < q.2 ⬝ᵥ (H q.1.2 *ᵥ q.2)}
  have hs : {((0,0):ℝ × ℝ)} ×ˢ Metric.sphere (0 : ι → ℝ) 1 ⊆ interior W := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change z = (0,0) at hz
    subst z
    have hx' : x ≠ 0 := by
      rw [Metric.mem_sphere,dist_zero_right] at hx
      exact norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt (fun q : (ℝ × ℝ) × (ι → ℝ) =>
        q.1.1^2 * (q.2 ⬝ᵥ (G q.1.2 *ᵥ q.2))) ((0,0),x) :=
      (continuous_fst.fst.continuousAt.pow 2).mul (quadratic_continuous g x)
    exact hc.eventually_lt (quadratic_continuous h x) (by
      simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] using hp x hx')
  obtain ⟨U,V,hU,_,h0,hS,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) isOpen_interior hs
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds (h0 (Set.mem_singleton _)))
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ A from
    nhdsWithin_le_nhds hA).and self_mem_nhdsWithin).exists
  refine ⟨u,hu',?_⟩
  filter_upwards [hB] with t ht x hx
  have hxV : x ∈ V := hS (by rwa [Metric.mem_sphere,dist_zero_right])
  have hxW : ((u,t),x) ∈ interior W := hUV ⟨hAB ⟨hu,ht⟩,hxV⟩
  exact (show ((u,t),x) ∈ W from interior_subset hxW)

omit [DecidableEq ι] in
theorem dominate (g : Entries G) (h : Entries H)
    (hp : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (H 0 *ᵥ x)) : Dominated G H := by
  obtain ⟨u,hu,hs⟩ := on_sphere g h hp
  refine ⟨u⁻¹,?_⟩
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t ht x
  by_cases hx : x = 0
  · simp only [hx,zero_dotProduct,mul_zero,le_refl]
  have hnorm := norm_pos_iff.mpr hx
  have he := (ht (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hnorm,inv_mul_cancel₀ hnorm.ne'])).le
  simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at he
  rw [inv_pow,le_inv_mul_iff₀ (sq_pos_of_pos hu)]
  rw [mul_left_comm (u^2),mul_left_comm (u^2)] at he
  rw [mul_le_mul_iff_right₀ (inv_pos.mpr hnorm),mul_le_mul_iff_right₀ (inv_pos.mpr hnorm)] at he
  exact he

end LocalGram

end
end HilbertMetric.PolynomialFrame
