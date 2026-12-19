import GaloisForLFunctions.HilbertMetric.Kernels.ControlIndex
import GaloisForLFunctions.HilbertMetric.Kernels.StateDimension

/-!
# Exact rank at every number of controls

For admissible controls the measurable divided-difference matrix is a
Gram matrix. Its rank depends only on the number of distinct controls
and gives the full sequence of controllability ranks.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

theorem single_seen (h : Depth N L) (S : Finset ℝ) :
    Submodule.span ℝ (Set.range (singleState h S)) = seen h S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact visible h i.1.property _
  rw [seen_le]
  intro t ht a
  let e := L.mkQ.comp (stimulus N t)
  rw [show response h t a = e a from rfl,e.pi_apply_eq_sum_univ a]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨t,ht⟩,i),rfl⟩)

theorem record_inj (h : Depth N L) (S : Finset ℝ) :
    Function.Injective ((record h S).comp (seen h S).subtype) := by
  intro x y he
  have hz : seen h S ≤ LinearMap.ker (scalar h (x.val-y.val)) := by
    conv => lhs; rw [← single_seen]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change scalar h (x.val-y.val) (singleState h S i) = 0
    rw [scalar_symm,map_sub,sub_eq_zero]
    exact congrFun he i
  exact Subtype.ext (sub_eq_zero.mp ((scalar_definite h _).mp
    (hz ((seen h S).sub_mem x.property y.property))))

theorem rank_seen (h : Depth N L) {S : Finset ℝ} (hs : Admissible S) :
    (samples N L S).rank = finrank ℝ (seen h S) := by
  have he := LinearMap.finrank_range_of_inj (record_inj h S)
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  rw [rank_eq_finrank_span_cols,sample_columns h hs,Set.range_comp,← Submodule.map_span,
    single_seen,he]

theorem rank_controls (h : Depth N L) {S : Finset ℝ} (hs : Admissible S) :
    (samples N L S).rank = finrank ℝ (reach h S.card) :=
  (rank_seen h hs).trans (size_seen h S)

theorem saturation (h : Depth N L) {S : Finset ℝ} (hs : Admissible S) :
    (samples N L S).rank = loss L ↔ horizon h ≤ S.card := by
  letI := h.finite
  rw [rank_seen h hs,← seen_iff,Submodule.eq_top_iff_finrank_eq]
  rfl

/-- The first repeated rank detects saturation without knowing the dimension. -/
theorem plateau (h : Depth N L) {S : Finset ℝ} {t : ℝ} (ht : t ∉ S)
    (hs : Admissible (insert t S)) :
    (samples N L S).rank = (samples N L (insert t S)).rank ↔ horizon h ≤ S.card := by
  letI := h.finite
  have hS : Admissible S :=
    fun x hx y hy => hs _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_of_mem hy)
  rw [rank_controls h hs,rank_controls h hS,Finset.card_insert_of_notMem ht,← stable_iff]
  exact ⟨Submodule.eq_of_le_of_finrank_eq (grow h _),fun e => by rw [e]⟩

end Memory

end
end HilbertMetric.PolynomialFrame
