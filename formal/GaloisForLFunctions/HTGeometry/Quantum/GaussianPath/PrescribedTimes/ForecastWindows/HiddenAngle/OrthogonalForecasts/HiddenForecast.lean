import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.OrthogonalForecasts.PhysicalPair

/-! # Precision of angle-dependent forecasts from both frozen arrays -/

open Set Real MeasureTheory
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.OrthogonalForecasts
noncomputable section

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

private theorem mean_window_price {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a b c : X → ℝ) (hb : Measurable b) (hc : Measurable c) {r : ℝ} (hr : 1≤r)
    {B : ℝ} (h : μ.real {x | closeReadings r (a x) (b x)}≤B) :
    (μ.real {x | a x∈Ioc (c x) (r*c x)}+μ.real {x | b x∈Ioc (c x) (r*c x)})/2≤(1+B)/2 := by
  let S := {x | a x∈Ioc (c x) (r*c x)}
  let T := {x | b x∈Ioc (c x) (r*c x)}
  have hT : MeasurableSet T := (measurableSet_lt hc hb).inter (measurableSet_le hb (hc.const_mul r))
  have hsub : S∩T⊆{x | closeReadings r (a x) (b x)} := fun _ hx => close_of_shared_window hr hx.1 hx.2
  change (μ.real S+μ.real T)/2≤(1+B)/2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [←measureReal_union_add_inter (μ:=μ) (s:=S) hT]
  exact add_le_add measureReal_le_one ((measureReal_mono hsub).trans h)

/-- Reveal both infinite arrays and a base angle of any independent law.
Hide a fair choice between that angle and its perpendicular. The center
of a forecast interval may use everything revealed. Its mean success
probability exceeds one half by at most the displayed coincidence cost. -/
theorem gaussian_hidden_angle_forecast_price (n j₁ s₁ j₂ s₂ : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c : ℝ × Arrays → ℝ) (hc : Measurable c) {r : ℝ} (hr : 1≤r) :
    let μ := ν.prod disorderPairs
    let left := {z : ℝ × Arrays | wait n j₁ s₁ z.1 z.2∈Ioc (c z) (r*c z)}
    let right := {z : ℝ × Arrays | wait n j₂ s₂ (z.1-π/2) z.2∈Ioc (c z) (r*c z)}
    (μ.real left+μ.real right)/2 ≤ (1+1024*sqrt (Fintype.card (ChainLabel (n+2)))*(r^2-1))/2 := by
  intro μ left right
  let A (z : ℝ × Arrays) := wait n j₁ s₁ z.1 z.2
  let B (z : ℝ × Arrays) := wait n j₂ s₂ (z.1-π/2) z.2
  let E := {z : ℝ × Arrays | closeReadings r (A z) (B z)}
  have hA : Measurable A := measurable_wait n j₁ s₁
  have hshift : Measurable (fun z : ℝ × Arrays => (z.1-π/2,z.2)) :=
    (measurable_fst.sub_const _).prodMk measurable_snd
  have hB : Measurable B := by
    simpa only [B,Function.comp_def] using (measurable_wait n j₂ s₂).comp hshift
  have hE : MeasurableSet E := measurable_close hA hB r
  apply mean_window_price μ A B c hB hc hr
  have hr₂ : 0≤r^2-1 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hr]
  apply product_price (μ:=ν) (ν:=disorderPairs) (E:=E) hE (mul_nonneg (by positivity) hr₂)
  exact fun u => perpendicular_wait_price n j₁ s₁ j₂ s₂ u hr

#print axioms gaussian_hidden_angle_forecast_price
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.OrthogonalForecasts
