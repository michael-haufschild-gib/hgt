import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Compactness.Lindelof

/-! # Null preimages at regular points, via local volume expansion -/

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A strict derivative bounded away from singularity gives a local
lower volume bound on arbitrary subsets. -/
theorem local_expansion {f : E → E} {x : E} {A : E →L[ℝ] E}
    (hf : HasStrictFDerivAt f A x) (hi : Function.Injective A) :
    ∃ (U : Set E) (m : ℝ≥0), IsOpen U ∧ x ∈ U ∧ 0 < m ∧ ∀ s ⊆ U,
      (m : ℝ≥0∞) * volume s ≤ volume (f '' s) := by
  have hd : A.det ≠ 0 := fun h =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)
  have hp : 0 < |A.det|.toNNReal := Real.toNNReal_pos.mpr (abs_pos.mpr hd)
  obtain ⟨m,hm,hlt⟩ := exists_between hp
  have h := mul_le_addHaar_image_of_lt_det volume A (ENNReal.coe_lt_coe.mpr hlt)
  obtain ⟨δ,hδ,hpos⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨s,hs,ha⟩ := hf.approximates_deriv_on_nhds (Or.inr (show 0 < δ from hpos))
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hs
  exact ⟨U,m,ho,hx,hm,fun t ht => hδ t f (ha.mono_set (ht.trans hU))⟩

theorem regular_null {f : E → E} {S N : Set E}
    (hf : ∀ x ∈ S, ∃ A : E →L[ℝ] E, HasStrictFDerivAt f A x ∧ Function.Injective A)
    (hN : volume N = 0) : volume (f ⁻¹' N ∩ S) = 0 := by
  have hloc (x : S) : ∃ U : Set E, IsOpen U ∧ x.val ∈ U ∧ volume (f ⁻¹' N ∩ U) = 0 := by
    obtain ⟨A,hA,hi⟩ := hf _ x.prop
    obtain ⟨U,m,ho,hx,hm,hl⟩ := local_expansion hA hi
    refine ⟨U,ho,hx,?_⟩
    have h := hl (f ⁻¹' N ∩ U) inter_subset_right
    have hz : volume (f '' (f ⁻¹' N ∩ U)) = 0 :=
      measure_mono_null (by rintro _ ⟨y,hy,rfl⟩; exact hy.1) hN
    exact (mul_eq_zero.mp (le_zero_iff.mp (h.trans_eq hz))).resolve_left
      (ENNReal.coe_pos.mpr hm).ne'
  choose U ho hx hz using hloc
  have hc : S ⊆ ⋃ x : S, U x := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩
  have hl : IsLindelof S := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨r,hr,hrc⟩ := hl.elim_countable_subcover U ho hc
  letI : Encodable r := hr.toEncodable
  apply measure_mono_null _ (measure_iUnion_null fun x : r => hz x.1)
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hrc hy.2)
  obtain ⟨hir,hyi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hir⟩,hy.1,hyi⟩

#print axioms regular_null
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
