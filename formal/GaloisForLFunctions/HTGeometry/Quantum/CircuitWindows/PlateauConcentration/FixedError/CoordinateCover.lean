import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! # A product-measure bound for overlapping spectral phase repairs -/

open scoped ENNReal
open Set MeasureTheory Finset
open scoped BigOperators

namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
noncomputable section

/-- Integrate one coordinate. The varying factors exhaust the Hölder weight,
and the other factors are constant on this coordinate line. -/
private theorem line_holder {I X : Type*} [Fintype I] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (S : Finset I) (g : I → X → ℝ≥0∞) (c : I → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (hc : ∀ i ∉ S, ∀ x, g i x = c i)
    (p : ℝ) (hp : 0 ≤ p) (hsum : ∑ _i ∈ S, p = 1) :
    ∫⁻ x, ∏ i, (g i x)^p ∂μ ≤ ∏ i, (∫⁻ x, g i x ∂μ)^p := by
  classical
  let B := Finset.univ \ S
  let C := ∏ i ∈ B, (c i)^p
  have hsplit (u : I → ℝ≥0∞) : ∏ i, u i = (∏ i ∈ S, u i) * ∏ i ∈ B, u i := by
    dsimp only [B]
    rw [←Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hline (x : X) : ∏ i, (g i x)^p = (∏ i ∈ S, (g i x)^p)*C := by
    rw [hsplit]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => congrArg (fun z : ℝ≥0∞ => z^p)
      (hc i (Finset.mem_sdiff.mp hi).2 x))
  have hconst (i : I) (hi : i ∈ B) : (∫⁻ x, g i x ∂μ) = c i := by
    simp only [hc i (Finset.mem_sdiff.mp hi).2,lintegral_const,measure_univ,mul_one]
  simp_rw [hline]
  rw [lintegral_mul_const _ (Finset.measurable_fun_prod _ (fun i _ => (hg i).pow_const p)), hsplit]
  simp_rw [Finset.prod_congr rfl (fun i (hi : i∈B) => congrArg (fun z : ℝ≥0∞ => z^p) (hconst i hi))]
  exact mul_le_mul_of_nonneg_right (ENNReal.lintegral_prod_norm_pow_le S (fun i _ => (hg i).aemeasurable)
    hsum (fun _ _ => hp)) (show 0 ≤ C from bot_le)

/-- A regular cover by coordinate-dependent factors. Repeated Hölder integrates
each variable with total active weight one. -/
theorem coordinate_cover_integral {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, MeasurableSpace (X j)] [∀ j, Nonempty (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (active : J → Finset I) (f : I → (∀ j, X j) → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hcoord : ∀ j i, i ∉ active j → ∀ x y, f i (Function.update x j y) = f i x)
    {p : ℝ} (hp : 0 ≤ p) (hsum : ∀ j, ∑ _i ∈ active j, p = 1) :
    ∫⁻ x, ∏ i, (f i x)^p ∂Measure.pi μ ≤ ∏ i, (∫⁻ x, f i x ∂Measure.pi μ)^p := by
  classical
  have hm : Measurable (fun x => ∏ i, (f i x)^p) := Finset.measurable_fun_prod _ (fun i _ => (hf i).pow_const p)
  have h (s : Finset J) (x : ∀ j, X j) :
      lmarginal μ s (fun z => ∏ i, (f i z)^p) x ≤ ∏ i, (lmarginal μ s (f i) x)^p := by
    induction s using Finset.induction_on generalizing x with
    | empty => simp
    | @insert j s hj ih =>
      rw [lmarginal_insert _ hm hj]
      apply (lintegral_mono (fun y => ih (Function.update x j y))).trans
      simp_rw [lmarginal_insert _ (hf _) hj]
      apply line_holder (μ j) (active j) _ (fun i => lmarginal μ s (f i) x) _ _ p hp (hsum j)
      · intro i
        exact ((hf i).lmarginal μ).comp (measurable_update x)
      · intro i hi y
        rw [lmarginal_update_of_notMem (hf i) hj]
        have he : f i ∘ (Function.update · j y) = f i := funext (fun z => hcoord j i hi z y)
        rw [he]
  let x : ∀ j, X j := fun _ => Classical.choice inferInstance
  simpa only [lmarginal_univ] using h Finset.univ x

#print axioms coordinate_cover_integral
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
