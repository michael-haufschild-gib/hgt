import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.RootProjection

/-! # Projection of common roots with a nonzero test on their local graphs -/

open Filter Set Metric MeasureTheory Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open private root_graph from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.RootProjection
noncomputable section

/-- A projected root set is null when a second analytic test vanishes
at its centers but takes a nonzero value on each local implicit graph.
Extra restrictions on the centers may be arbitrary. -/
theorem graph_projection_null {n : ℕ} {W Z : Set ((Fin n → ℝ) × ℝ)}
    (ho : IsOpen W) (hZW : Z⊆W) {F : (Fin n → ℝ) × ℝ → ℝ}
    {G : (Fin n → ℝ) × ℝ → ℂ} (hF : AnalyticOnNhd ℝ F W) (hG : AnalyticOnNhd ℝ G W)
    (hz : ∀ p∈Z, F p=0 ∧ fderiv ℝ F p (0,1)≠0 ∧ G p=0)
    (hsep : ∀ x t, (x,t)∈Z → ∀ (f : (Fin n → ℝ) → ℝ), f x=t →
      ∀ r>0, AnalyticOnNhd ℝ f (ball x r) →
      (∀ y∈ball x r, (y,f y)∈W ∧ F (y,f y)=0) →
      ∃ y∈ball x r, G (y,f y)≠0) : volume (Prod.fst '' Z)=0 := by
  have chart (p : ↥Z) : ∃ O, IsOpen O ∧ p.val∈O ∧ volume (Prod.fst '' (O∩Z))=0 := by
    rcases p with ⟨⟨x,t⟩,hp⟩
    obtain ⟨hzero,hd,hgz⟩ := hz _ hp
    obtain ⟨f,hf,hx,hgraph⟩ := root_graph (hF _ (hZW hp)) hzero hd
    have hnear : ∀ᶠ u in 𝓝 (x,t), u∈W ∧ (F u=0 ↔ f u.1=u.2) :=
      Filter.Eventually.and (ho.mem_nhds (hZW hp)) hgraph
    obtain ⟨A,hA,B,hB,hbox⟩ := mem_nhds_prod_iff.mp hnear
    obtain ⟨V,hVB,hoV,htV⟩ := _root_.mem_nhds_iff.mp hB
    have hV := hf.continuousAt.eventually (hoV.mem_nhds (hx.symm ▸ htV))
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hA (hV.and hf.eventually_analyticAt))
    have row {y} (hy : y∈ball x r) : (y,f y)∈W ∧ F (y,f y)=0 := by
      obtain ⟨hw,he⟩ := hbox (show (y,f y)∈A ×ˢ B from ⟨(hsub hy).1,hVB (hsub hy).2.1⟩)
      exact ⟨hw,he.mpr rfl⟩
    let g (y : Fin n → ℝ) := G (y,f y)
    have hg : AnalyticOnNhd ℝ g (ball x r) := fun y hy => (hG _ (row hy).1).comp
      (f:=fun y => (y,f y)) (analyticAt_id.prod (hsub hy).2.2)
    obtain ⟨v,hv,hgv⟩ := hsep x t hp f hx r hr (fun y hy => (hsub hy).2.2) (fun _ hy => row hy)
    obtain ⟨L,hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L (g v)≠0 := by
      by_cases hre : (g v).re=0
      · exact ⟨Complex.imCLM,fun him => hgv (Complex.ext hre him)⟩
      · exact ⟨Complex.reCLM,hre⟩
    have hg0 : g x=0 := by simpa only [g,hx] using hgz
    have hn := analytic_preimage_volume_eq_zero_ball hr (Subset.rfl)
      (fun y hy => (L.analyticAt _).comp (hg y hy))
      ⟨x,mem_ball_self hr,v,hv,by change L (g x)≠L (g v); rw [hg0,map_zero]; exact hL.symm⟩
      ({0}:Set ℝ) (measure_singleton _)
    refine ⟨ball x r ×ˢ V,isOpen_ball.prod hoV,⟨mem_ball_self hr,htV⟩,measure_mono_null ?_ hn⟩
    rintro _ ⟨⟨y,u⟩,⟨⟨hy,hu⟩,hyu⟩,rfl⟩
    have he := (hbox (show (y,u)∈A ×ˢ B from ⟨(hsub hy).1,hVB hu⟩)).2.mp (hz _ hyu).1
    refine ⟨hy,?_⟩
    change L (G (y,f y))=0
    rw [he,(hz _ hyu).2.2,map_zero]
  choose O ho' hm hn using chart
  have cover : Z⊆⋃ p : ↥Z, O p := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hm _⟩
  obtain ⟨C,hC,hcov⟩ := (isLindelof_iff_lindelofSpace.mpr (inferInstance : LindelofSpace ↥Z)).elim_countable_subcover O ho' cover
  apply measure_mono_null _ ((measure_biUnion_null_iff hC).mpr fun i _ => hn i)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨i,hi,hh⟩ := by simpa only [mem_iUnion,exists_prop] using hcov hp
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,p,⟨hh,hp⟩,rfl⟩⟩

#print axioms graph_projection_null
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
