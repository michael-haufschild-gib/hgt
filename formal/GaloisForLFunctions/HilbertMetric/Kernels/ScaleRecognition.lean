import GaloisForLFunctions.HilbertMetric.Kernels.ScaleLaw

/-!
# Reading the obstruction to separation from lengths

A metric multiplying along the scale parameter contracts under halving.
On positive input scales this follows by applying the matrix at the square
root of the scale on the left and right. Bounded transport then forces
the separation of all powers. Any one of the equivalent tests detects
the coupling.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open Filter Topology
variable [Fintype ι] [DecidableEq ι] {L : Family ι}

theorem scale_contracts (N : ℕ) (L : Family ι) {s : ℝ} (hs : |s| ≤ 1) (v : ι → ℝ) :
    form (metric N L) s v ≤ v ⬝ᵥ v := by
  rw [metric,gram_form,← size_sq_real]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (inner_contracts (frame_inner _ _) hs v)

theorem scale_mono (h : ScaleLaw (metric N L)) {s t : ℝ} (hs : |s| ≤ 1) (ht : 0 < t)
    (x : ι → ℝ) : form (metric N L) (s*t) x ≤ form (metric N L) t x := by
  let r := Real.sqrt t
  let G := metric N L
  have hr : r * r = t := Real.mul_self_sqrt ht.le
  have he : atScale (s*t) G = atScale r G * atScale s G * atScale r G := by
    rw [← h,← h,mul_comm r s,mul_assoc,hr]
  have he' : atScale t G = atScale r G * atScale r G := by rw [← h,hr]
  have hg : (atScale r G)ᵀ = atScale r G := by
    rw [← scale_transpose,show Gᵀ = G from sym_gram _]
  have hx : atScale r G *ᵥ x = x ᵥ* atScale r G :=
    (congrArg (fun M : Matrix ι ι ℝ => M *ᵥ x) hg.symm).trans (mulVec_transpose _ _)
  change form G (s*t) x ≤ form G t x
  rw [form,form,he,he',← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    hx,dotProduct_mulVec x (atScale r G),dotProduct_mulVec x (atScale r G)]
  exact scale_contracts N L hs (x ᵥ* atScale r G)

omit [DecidableEq ι] in
theorem move_metric (M : PolyMatrix ι ι) (s t : ℝ) (v : ι → ℝ) :
    form (gram (move s M)) t v = form (gram M) (s*t) v := by
  rw [gram_form,gram_form,move_at]

theorem scale_law_iff (h : Depth N L) : ScaleLaw (metric N L) ↔ Split L := by
  refine ⟨?_,split_metric h⟩
  intro hg
  apply (transport h (by norm_num : (0:ℝ) < 1/2) (by norm_num)).mp
  rw [bounded_transform (frame_det h)]
  apply divide_of_bound (frame_det h) (c := 1)
  apply Frequently.filter_mono _ (nhdsGT_le_nhdsNE _)
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro x
  rw [one_pow,one_mul,move_metric]
  exact scale_mono hg (by norm_num) ht x

/-- Equality of the two procedures on the Gram matrices is detected
by testing a single fixed change of scale on the underlying rows. -/
theorem two_scales (h : Depth N L) {s : ℝ} (hs : 0 < s) (hne : s ≠ 1) :
    ScaleLaw (metric N L) ↔ Transforms (frame N L) (move s (frame N L)) :=
  (scale_law_iff h).trans (transport h hs hne).symm

end
end HilbertMetric.PolynomialFrame
