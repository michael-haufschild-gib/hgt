import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.FirstScale

/-! # Relative coincidence price for two independent physical first returns -/

open Set Real MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.OrthogonalForecasts
open ForecastWindows
noncomputable section

/-- If two positive dates fit one interval of multiplicative span r,
the second belongs to this interval about the first. -/
def closeReadings (r a b : ℝ) : Prop := 0<a ∧ a/r<b ∧ b≤r*a

theorem close_of_shared_window {r a b c : ℝ} (hr : 1≤r)
    (ha : a∈Ioc c (r*c)) (hb : b∈Ioc c (r*c)) : closeReadings r a b := by
  have hp : 0<r := zero_lt_one.trans_le hr
  have hc : 0<c := by
    by_contra! hn
    have h := mul_le_mul_of_nonpos_right hr hn
    exact ha.1.not_ge (ha.2.trans (by simpa only [one_mul] using h))
  refine ⟨hc.trans ha.1,?_,hb.2.trans (mul_le_mul_of_nonneg_left ha.1.le hp.le)⟩
  exact lt_of_le_of_lt ((div_le_iff₀ hp).mpr (ha.2.trans_eq (mul_comm r c))) hb.1

theorem measurable_close {X : Type*} [MeasurableSpace X] {a b : X→ℝ}
    (ha : Measurable a) (hb : Measurable b) (r : ℝ) : MeasurableSet {x | closeReadings r (a x) (b x)} :=
  (measurableSet_lt measurable_const ha).inter
    ((measurableSet_lt (ha.div_const r) hb).inter (measurableSet_le hb (ha.const_mul r)))

/-- Integrating a uniform section bound against an independent probability
measure preserves the bound. -/
theorem product_price {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (X×Y)} (hE : MeasurableSet E) {b : ℝ} (hb : 0≤b)
    (hrow : ∀ x, ν.real (Prod.mk x ⁻¹' E)≤b) : (μ.prod ν).real E≤b := by
  have hprice (x : X) : ν (Prod.mk x ⁻¹' E)≤ENNReal.ofReal b := by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hrow x)
  have htotal : (μ.prod ν) E≤ENNReal.ofReal b := by
    rw [Measure.prod_apply hE]
    simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ:=μ) hprice
  simpa only [measureReal_def,ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal

/-- Conditional on an independent positive date, the entire relative
coincidence window costs at most the square-root dimension times its
relative width. The first date can be any measurable statistic. -/
theorem independent_relative_price (n j s : ℕ) (a : (PrefixIndex n→ℝ)→ℝ) (ha : Measurable a)
    {r : ℝ} (hr : 1≤r) :
    let μ := Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1
    let Δ := crossingWait n j s
    (μ.prod μ).real {p | closeReadings r (a p.1) (Δ p.2)} ≤
      1024*sqrt (Fintype.card (ChainLabel (n+2)))*(r^2-1) := by
  intro μ Δ
  let C := 1024*sqrt (Fintype.card (ChainLabel (n+2)))
  let E := {p : (PrefixIndex n→ℝ) × (PrefixIndex n→ℝ) | closeReadings r (a p.1) (Δ p.2)}
  have hE : MeasurableSet E := measurable_close (ha.comp measurable_fst)
    ((measurable_crossingWait ..).comp measurable_snd) r
  have hp := zero_lt_one.trans_le hr
  have hw : 0≤r^2-1 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hr]
  have hC : 0≤C*(r^2-1) := mul_nonneg (by dsimp [C]; positivity) hw
  apply product_price hE hC
  intro x
  by_cases hx : 0<a x
  · let t := a x/r
    have ht : 0<t := div_pos hx hp
    have hrt : r*t=a x := by dsimp [t]; rw [mul_comm,div_mul_cancel₀ _ hp.ne']
    have hend : t+(r^2-1)*t=r*a x := calc
      _ = r*(r*t) := by ring
      _ = _ := by rw [hrt]
    have hset : Prod.mk x ⁻¹' E = {y | Δ y∈Ioc t (t+(r^2-1)*t)} := by
      ext y
      rw [hend]
      exact ⟨fun h => h.2, fun h => ⟨hx,h⟩⟩
    have h := first_wait_window n j s ht (mul_nonneg hw ht.le)
    change μ.real {y | Δ y∈Ioc t (t+(r^2-1)*t)} ≤ C*((r^2-1)*t)/t at h
    rw [←mul_assoc,mul_div_cancel_right₀ _ ht.ne'] at h
    rw [hset]
    exact h
  · have he : Prod.mk x ⁻¹' E=∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hx h.1
    simp only [he,measureReal_empty,hC]

#print axioms independent_relative_price
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.OrthogonalForecasts
