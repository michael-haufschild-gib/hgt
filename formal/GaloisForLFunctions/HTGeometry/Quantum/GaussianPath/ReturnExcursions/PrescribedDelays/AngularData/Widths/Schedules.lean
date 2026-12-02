import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.PrescribedDelays.AngularData.Widths.Physical
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Total observable width after the original crossing -/

open MeasureTheory Filter Real Set Topology
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.PrescribedDelays
open PrescribedTimes ShortWindows BlockDilations.AdaptiveCuts
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- Across all prescheduled observations after the original crossing,
each instant pays one inverse-size cluster and each window pays its
length. Summability of that total charge gives eventual pathwise
avoidance on the same frozen chain. -/
theorem gaussian_total_observation_width :
    ∃ c>0, ∀ (J : ℕ→ℕ) (T w : (k : ℕ)→Fin (J k)→ℝ),
      (∀ k i, 0≤T k i) → (∀ k i, 0≤w k i) →
      let charge (k : ℕ) := let K : ℝ := (k+3:ℕ)
        ((J k:ℝ)/K+∑ i, w k i)/aggregateSeamHorizon K
      let hits (k : ℕ) := ⋃ i, crossingWindow k c (T k i) (w k i)
      (Tendsto charge atTop (𝓝 0) → Tendsto (fun k => pathPauliDisorderLaw.real (hits k)) atTop (𝓝 0)) ∧
      (Summable charge → ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ω∉hits k) := by
  obtain ⟨c,hc,C,hC,B,hm,hgood,hprice⟩ := gaussian_crossing_width_price
  refine ⟨c,hc,?_⟩
  intro J T w hT hw charge hits
  let μ := pathPauliDisorderLaw
  let F (k : ℕ) := hits k \ B k
  have hbound : ∀ᶠ k : ℕ in atTop, μ.real (F k)≤C*charge k := by
    filter_upwards [hprice] with k hk
    let K : ℝ := (k+3:ℕ)
    let V (i : Fin (J k)) := crossingWindow k c (T k i) (w k i)
    have hsub : F k⊆⋃ i, (V i \ B k) := by
      rintro ω ⟨hx,hb⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,hi,hb⟩
    apply (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans _)
    calc
      _ ≤ ∑ i, C*(1/K+w k i)/aggregateSeamHorizon K := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [preimage_univ,inter_univ,probReal_univ,mul_one] using
          hk univ MeasurableSet.univ (fun _ _ _ _ => mem_univ _) _ (hT k i) _ (hw k i)
      _ = C*charge k := by
        rw [←Finset.sum_div,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        dsimp only [charge,K]
        ring
  constructor
  · intro ht
    have hb := probability_vanishes μ B hm hgood
    have hc' : Tendsto (fun k => μ.real (B k)+C*charge k) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using hb.add (ht.const_mul C)
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hc'
    filter_upwards [hbound] with k hk
    have hsub : hits k⊆B k∪F k := fun ω hx => by
      by_cases hh : ω∈B k
      · exact Or.inl hh
      · exact Or.inr ⟨hx,hh⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hk))
  · intro hs
    have hseries : Summable (fun k => μ.real (F k)) :=
      (hs.mul_left C).of_norm_bounded_eventually_nat (by
        filter_upwards [hbound] with k hk
        simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] using hk)
    have hf : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω∉F k := by
      apply ae_eventually_notMem
      simpa only [ofReal_measureReal (measure_ne_top μ _)] using hseries.tsum_ofReal_ne_top
    filter_upwards [hf,hgood] with ω hω hB
    filter_upwards [hω,hB] with k hk hkb
    exact fun hhit => hk ⟨hhit,hkb⟩

#print axioms gaussian_total_observation_width
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.PrescribedDelays
