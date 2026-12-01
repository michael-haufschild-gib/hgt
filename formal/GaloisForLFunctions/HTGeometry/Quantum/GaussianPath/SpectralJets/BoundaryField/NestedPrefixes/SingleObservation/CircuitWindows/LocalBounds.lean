import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Compactness.Lindelof

/-! # Combining probability bounds obtained with locally frozen eigenspaces -/

open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
noncomputable section

/-- Local upper probabilities with the same density bound sum without
a factor for the number of neighborhoods. The exceptional parameters
outside the charts may form any null set. -/
theorem probability_bound_of_local {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (A : ℕ → Set ℝ) (p : ℝ≥0∞) {Z : Set ℝ} (hZ : ∀ᵐ x ∂μ, x∈Z)
    (chart : ∀ x∈Z, ∃ O : Set ℝ, IsOpen O ∧ x∈O ∧
      ∀ B : Set ℝ, MeasurableSet B → B⊆O →
        atTop.limsup (fun n => μ (B∩A n)) ≤ p*μ B) :
    atTop.limsup (fun n => μ (A n)) ≤ p := by
  choose O ho hx hprob using fun x : ↥Z => chart x.val x.property
  have cov : Z⊆⋃ x : ↥Z, O x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨C,hC,hcov⟩ := (isLindelof_iff_lindelofSpace.mpr
    (inferInstance : LindelofSpace ↥Z)).elim_countable_subcover O ho cov
  obtain ⟨x,hxZ⟩ := hZ.exists
  obtain ⟨j,hj,_⟩ := by simpa only [mem_iUnion,exists_prop] using hcov hxZ
  obtain ⟨f,rfl⟩ := hC.exists_eq_range ⟨j,hj⟩
  let B := disjointed fun i => O (f i)
  have hB (i) : MeasurableSet (B i) := MeasurableSet.disjointed (fun j => (ho (f j)).measurableSet) i
  have hmass : (∑' i, μ (B i))≤1 := by
    rw [←measure_iUnion (disjoint_disjointed _) hB]
    exact prob_le_one
  have hall : ∀ᵐ x ∂μ, x∈⋃ i, B i := hZ.mono fun x h => by
    rw [show (⋃ i, B i)=⋃ i, O (f i) from iUnion_disjointed]
    obtain ⟨u,⟨i,rfl⟩,hu⟩ := by simpa only [mem_iUnion,exists_prop] using hcov h
    exact mem_iUnion.mpr ⟨i,hu⟩
  let F (n i : ℕ) := μ (B i ∩ A n)
  have upper (n : ℕ) : μ (A n)≤∫⁻ i, F n i ∂Measure.count := by
    rw [lintegral_count]
    apply le_trans _ (measure_iUnion_le fun i => B i ∩ A n)
    apply measure_mono_ae
    filter_upwards [hall] with x hx hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,hA⟩
  have hfin : (∫⁻ i, μ (B i) ∂Measure.count)≠⊤ := by
    rw [lintegral_count]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hmass
  have fatou := limsup_lintegral_le (μ:=Measure.count) (fun i => μ (B i))
    (f:=F) (fun _ => measurable_of_countable _)
    (fun _ => .of_forall fun _ => measure_mono inter_subset_left) hfin
  refine ((Filter.limsup_le_limsup (.of_forall upper)).trans fatou).trans ?_
  rw [lintegral_count]
  calc (∑' i, atTop.limsup (fun n => F n i)) ≤ ∑' i, p*μ (B i) :=
         ENNReal.tsum_le_tsum fun i => hprob (f i) _ (hB i) (disjointed_subset _ _)
       _ = p*(∑' i, μ (B i)) := ENNReal.tsum_mul_left
       _ ≤ p := (mul_le_mul_right hmass p).trans_eq (mul_one p)

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
