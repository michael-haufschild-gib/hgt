import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Sparse real expansions preserving the total absolute coefficient weight -/

open Module Finset Set
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
noncomputable section
variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem compress_mean (f : I → E) (w : I → ℝ) (hw : ∀ i, 0≤w i)
    (hm : ∑ i, w i=1) :
    ∃ d ≤ finrank ℝ E+1, ∃ (j : Fin d → I) (b : Fin d → ℝ),
      (∀ i, 0≤b i) ∧ (∑ i, b i)=1 ∧ (∑ i, b i • f (j i))=∑ i, w i • f i := by
  classical
  have hx : ∑ i, w i • f i ∈ convexHull ℝ (range f) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hm (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  obtain ⟨J,hJ,g,c,hg,hi,hc,hs,hv⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI : Fintype J := hJ
  choose k hk using fun i => hg (mem_range_self i)
  let e := (Fintype.equivFin J).symm
  have hd := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (vectorSpan ℝ (range g)).finrank_le 1)
  refine ⟨_,hd,k ∘ e,c ∘ e,fun i => (hc (e i)).le,(Equiv.sum_comp e c).trans hs,?_⟩
  simpa only [Function.comp_apply,hk] using (Equiv.sum_comp e (fun i => c i • g i)).trans hv

/-- A signed expansion can be compressed to at most one more term than
the real response dimension, preserving both its value and total absolute
coefficient weight. Carathéodory is applied to the signed generators. -/
theorem sparse_expansion_preserving_weight (f : I → E) (a : I → ℝ) :
    ∃ d ≤ finrank ℝ E+1, ∃ (j : Fin d → I) (b : Fin d → ℝ),
      (∑ i, |b i|)=(∑ i, |a i|) ∧ (∑ i, b i • f (j i))=∑ i, a i • f i := by
  classical
  let L := ∑ i, |a i|
  have hL : 0≤L := sum_nonneg fun i _ => abs_nonneg _
  by_cases hz : L=0
  · have ha (i : I) : a i=0 := abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (a i))).mp hz i (mem_univ _))
    exact ⟨0,Nat.zero_le _,Fin.elim0,Fin.elim0,by simp [ha],by simp [ha]⟩
  let sign (i : I) : ℝ := if a i<0 then -1 else 1
  let g (i : I) := sign i • f i
  have hsg (i : I) : |sign i|=1 := by by_cases h : a i<0 <;> simp [sign,h]
  have hsa (i : I) : |a i| * sign i=a i := by
    by_cases h : a i<0
    · simp [sign,h,abs_of_neg h]
    · simp [sign,h,abs_of_nonneg (le_of_not_gt h)]
  obtain ⟨d,hd,j,c,hc,hm,hv⟩ := compress_mean g (fun i => |a i| / L)
    (fun i => div_nonneg (abs_nonneg _) hL) (by
      simp only [div_eq_mul_inv,←Finset.sum_mul]
      exact mul_inv_cancel₀ hz)
  refine ⟨d,hd,j,fun i => L*c i*sign (j i),?_,?_⟩
  · change (∑ i, |L*c i*sign (j i)|)=L
    simp only [abs_mul,hsg,abs_of_nonneg hL,abs_of_nonneg (hc _),mul_one,←mul_sum,hm]
  · have ha (i : I) : L*(|a i| / L)=|a i| := by field_simp
    have hv' := congrArg (L • ·) hv
    simpa only [Finset.smul_sum,smul_smul,g,←mul_assoc,ha,hsa] using hv'

#print axioms sparse_expansion_preserving_weight
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
