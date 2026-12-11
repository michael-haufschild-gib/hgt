import GaloisForLFunctions.HTGeometry.WeightedPortmanteau
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PhysicalClock

/-! # Weighted sharp tests on physical clocks -/
open Filter MeasureTheory Set Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
noncomputable section
open private tick_rate from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PhysicalClock

/-- A bounded nonnegative continuous observable can be added to one before
taking its logarithm. Removing the constant transfers sharp weighted
Portmanteau to observables that may vanish. -/
theorem sharp_weighted_clock {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (x : ℕ→X) (μ : ProbabilityMeasure X) (hμ : Tendsto (integerClockPrefixLaw x) atTop (𝓝 μ))
    (B : Set X) (hB : MeasurableSet B) (hb : (μ : Measure X) (frontier B)=0)
    (g : C(X,ℝ)) (hg : ∀ z, 0≤g z) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N+1), if x k∈B then g (x k) else 0)/(N+1)) atTop
      (𝓝 (∫ z in B, g z ∂(μ : Measure X))) := by
  let q : C(X,ℝ) := ⟨fun z => Real.log (g z+1),
    (g.continuous.add continuous_const).log (fun z => (by linarith only [hg z] : 0<g z+1).ne')⟩
  have he (z : X) : Real.exp (q z)=g z+1 := Real.exp_log (by linarith only [hg z])
  have hs := tendsto_setIntegral_exp_of_null_frontier hμ q hB hb
  have h₁ := tendsto_setIntegral_exp_of_null_frontier hμ (0 : C(X,ℝ)) hB hb
  have hform (ν : ProbabilityMeasure X) : (∫ z in B, Real.exp (q z) ∂(ν : Measure X))-
      (∫ z in B, Real.exp ((0 : C(X,ℝ)) z) ∂(ν : Measure X))=∫ z in B, g z ∂(ν : Measure X) := by
    simp only [he,ContinuousMap.zero_apply,Real.exp_zero]
    rw [integral_add (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const 1),add_sub_cancel_right]
  have ht := hs.sub h₁
  simp only [hform] at ht
  apply ht.congr
  intro N
  rw [←integral_indicator hB,integerClockPrefixLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_finite _).aemeasurable (g.continuous.measurable.indicator hB).aestronglyMeasurable]
  change (∫ i : Fin (N+1), B.indicator g (x i.val) ∂(PMF.uniformOfFintype _).toMeasure)=_
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,←Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => B.indicator g (x j)) (N+1)]
  simp only [Set.indicator_apply,Nat.cast_succ,div_eq_inv_mul]

/-- A clock of spacing τ supplies 1/τ samples per unit of physical time,
independently of the bounded weights already present in its prefix law. -/
theorem weighted_tick_rate (w : ℕ→ℝ) (a τ b : ℝ) (hτ : 0<τ)
    (hw : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N+1), w k)/(N+1)) atTop (𝓝 b)) :
    Tendsto (fun T : ℝ => (∑ k ∈ tickIndices a τ T, w k)/T) atTop (𝓝 (b/τ)) := by
  let n (T : ℝ) := ⌊(T-a)/τ⌋₊
  have hn : Tendsto n atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    refine tendsto_atTop.mpr fun z => ?_
    filter_upwards [eventually_ge_atTop (a+z*τ)] with T hT
    exact (le_div_iff₀ hτ).mpr (by linarith only [hT])
  have hne (N : ℕ) : (N:ℝ)+1≠0 := by positivity
  have hc := tick_rate (fun _ => True) a τ 1 hτ (by simp [countTicks,hne])
  have hcard : Tendsto (fun T : ℝ => ((tickIndices a τ T).card:ℝ)/T) atTop (𝓝 (1/τ)) := by
    simpa using hc
  have h := (hw.comp hn).mul hcard
  rw [mul_one_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop a] with T hT
  simp only [Function.comp_apply,tickIndices,if_neg hT.not_gt,Finset.card_range,Nat.cast_succ,n]
  field_simp

#print axioms sharp_weighted_clock
#print axioms weighted_tick_rate
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
