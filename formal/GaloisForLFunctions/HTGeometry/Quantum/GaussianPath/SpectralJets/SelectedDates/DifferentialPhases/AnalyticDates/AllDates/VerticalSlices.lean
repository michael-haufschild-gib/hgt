import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.MultipleRoots

/-! # Excluding analytic contacts at all times on almost every parameter fiber -/

open Filter Topology Set MeasureTheory Metric
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section
private abbrev Parameters (n : ℕ) := Fin n → ℝ

/-- If an analytic zero set contains no graph on an open ball,
almost every parameter avoids it at all times. Rational time slices
discard fibers on which the time equation vanishes locally. -/
theorem ae_no_analytic_contact {n : ℕ} {U : Set (Parameters n × ℝ)} (hU : IsOpen U)
    (f : Parameters n × ℝ → ℝ) (hf : AnalyticOnNhd ℝ f U)
    (hg : ∀ (g : Parameters n → ℝ) (x : Parameters n) (r : ℝ), 0<r →
      AnalyticOnNhd ℝ g (ball x r) → (∀ y∈ball x r, (y,g y)∈U) →
      ∃ y∈ball x r, f (y,g y)≠0) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, (x,t)∈U → f (x,t)≠0 := by
  let F (p : Parameters n × ℝ) := (f p:ℂ)
  have hF : AnalyticOnNhd ℝ F U := fun p hp => (Complex.ofRealCLM.analyticAt _).comp (hf p hp)
  have hnull := incidence_projection_null hU F hF (fun g x r hr ha hu => by
    obtain ⟨y,hy,hh⟩ := hg g x r hr ha hu
    exact ⟨y,hy,Complex.ofReal_ne_zero.mpr hh⟩) f
  have hrat (q : ℚ) : ∀ᵐ x ∂volume, (x,(q:ℝ))∈U → f (x,(q:ℝ))≠0 := by
    let V := {x : Parameters n | (x,(q:ℝ))∈U}
    have hVo : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
    have h := AlgebraicCurves.analytic_zero_null hVo (f:=fun x => F (x,q))
      (fun x hx => (hF _ hx).comp (f:=fun y : Parameters n => (y,(q:ℝ))) (analyticAt_id.prod analyticAt_const)) (fun x _ r hr hs => by
        obtain ⟨y,hy,hh⟩ := hg (fun _ => q) x r hr (fun _ _ => analyticAt_const) hs
        exact ⟨y,hy,Complex.ofReal_ne_zero.mpr hh⟩)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx hu hz
    exact hx ⟨hu,Complex.ofReal_eq_zero.mpr hz⟩
  filter_upwards [ae_all_iff.mpr hrat,measure_eq_zero_iff_ae_notMem.mp hnull] with x hx he t hu hz
  apply he
  refine ⟨(x,t),⟨hu,Complex.ofReal_eq_zero.mpr hz,hf _ hu,hz,?_⟩,rfl⟩
  intro h
  have hpair : ∀ᶠ u : ℝ in 𝓝 t, (x,u)∈U := (continuous_const.prodMk continuous_id).continuousAt (hU.mem_nhds hu)
  have hmem : {u : ℝ | (x,u)∈U ∧ f (x,u)=0}∈𝓝 t :=
    (hpair.and h).mono fun _ hh => ⟨hh.1,not_not.mp hh.2⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨q,hq,hlt⟩ := exists_rat_btwn (show t<t+r by linarith only [hr])
  have hy : (q:ℝ)∈ball t r := by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]; linarith only [hlt]
  exact hx q (hs hy).1 (hs hy).2

#print axioms ae_no_analytic_contact
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
