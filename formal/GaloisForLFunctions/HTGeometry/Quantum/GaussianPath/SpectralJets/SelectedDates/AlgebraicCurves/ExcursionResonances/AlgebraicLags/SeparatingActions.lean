import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.ActionVariation

/-! # Simultaneous separation of all actions near an algebraic lag -/

open Set MeasureTheory Metric Filter Finset Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AlgebraicTimes
noncomputable section

/-- One endpoint of a line separates every balanced character of the
candidate crossing clock. Its choice is simultaneous because each
individual analytic level set in the ball has zero volume. -/
theorem lag_separating_endpoint {k : ℕ} (a : Levels k → ℤ) (ha : ∑ i, a i=0)
    (κ : ℝ) (hκ : Transcendental ℚ κ) (f : Couplings k → ℝ) (i : Levels k)
    (x : Couplings k) (r : ℝ) (hr : 0<r)
    (hs : ball x r ⊆ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)))
    (hd : ∀ y∈ball x r, rowValue a y≠0) (hf : AnalyticOnNhd ℝ f (ball x r))
    (q : (Parameters (Fintype.card (ChainLabel (k+3))))[X])
    (hq : ∀ y∈ball x r, timeValue q (y,f y)=0 ∧ timeValue q.derivative (y,f y)≠0)
    (ht : Transcendental ℚ (rowValue a x*f x)) :
    ∃ y∈ball x r, ∀ m : {j // j≠i} → ℤ, m≠0 →
      (κ/rowValue a x-f x)*rowValue (extendRow i m) x≠(κ/rowValue a y-f y)*rowValue (extendRow i m) y := by
  let T := {m : {j // j≠i} → ℤ // m≠0}
  let A (m : T) (v : Couplings k) := (κ/rowValue a v-f v)*rowValue (extendRow i m.val) v
  have hx := mem_ball_self (x:=x) hr
  have H (m : T) : volume (ball x r ∩ A m ⁻¹' {A m x})=0 := by
    obtain ⟨v,hv,hne⟩ := lag_action_varies a (extendRow i m.val) ha (extendRow_sum i m.val)
      (extendRow_ne i m.val m.property) κ hκ f x r hr hs hd hf.continuousOn
      (fun v hv => rational_specialization v _ q (hq _ hv).1 (hq _ hv).2) ht
    apply analytic_preimage_volume_eq_zero_ball hr (Subset.rfl)
    · intro v hv
      exact ((analyticAt_const.div (row_analytic a (hs hv)) (hd v hv)).sub (hf v hv)).mul
        (row_analytic (extendRow i m.val) (hs hv))
    · exact ⟨x,hx,v,hv,hne⟩
    · exact measure_singleton _
  obtain ⟨v,hv,hball⟩ := (Measure.dense_of_ae (ae_all_iff.mpr fun m => measure_eq_zero_iff_ae_notMem.mp (H m))).exists_mem_open
    isOpen_ball ⟨x,hx⟩
  exact ⟨v,hball,fun m hm h => hv ⟨m,hm⟩ ⟨hball,h.symm⟩⟩

#print axioms lag_separating_endpoint
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
