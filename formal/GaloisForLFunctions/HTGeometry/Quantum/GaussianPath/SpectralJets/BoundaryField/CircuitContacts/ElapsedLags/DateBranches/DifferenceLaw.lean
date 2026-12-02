import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.AnalyticGraphs
import Mathlib.Topology.Instances.Rat

/-! # Null-set forecasts for differences of analytic contact dates -/

open Set Filter MeasureTheory Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
noncomputable section

private theorem analytic_graph_avoids (g : ℝ→ℝ) (S : Set ℝ) (hS : volume S=0) :
    ∀ᵐ y : ℝ ∂(volume : Measure ℝ), AnalyticAt ℝ g y → g y∈S → ∃ q : ℚ, g q=g y := by
  let f (p : ℝ×ℝ) := g p.2-p.1
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (horizontal_zero_projection f S hS)] with y hy hg hs
  by_contra hq
  apply hy
  have ha : AnalyticAt ℝ f (g y,y) := (hg.comp (f:=Prod.snd) analyticAt_snd).sub analyticAt_fst
  refine ⟨(g y,y),⟨hs,ha,sub_self _,?_⟩,rfl⟩
  by_contra hh
  have hc : ∀ᶠ z in 𝓝 y, f (g y,z)=0 := by simpa only [not_frequently,not_not] using hh
  obtain ⟨O,hO,ho,hy⟩ := mem_nhds_iff.mp hc
  have hQ : Dense (range ((↑) : ℚ→ℝ)) := Rat.denseRange_cast
  obtain ⟨_,⟨q,rfl⟩,hq'⟩ := hQ.exists_mem_open ho ⟨y,hy⟩
  exact hq ⟨q,sub_eq_zero.mp (hO hq')⟩

/-- For any countable family of time graphs, every singular difference
of two analytic branches is supported on their countably many rational-field
readings. One set of possible atoms works for every null forecast. -/
theorem analytic_graph_differences (G : Set (ℝ→ℝ)) (hG : G.Countable) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ S : Set ℝ, volume S=0 →
      ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ∀ g∈G, ∀ h∈G,
        AnalyticAt ℝ g y → AnalyticAt ℝ h y → g y-h y∉S \ C := by
  letI : Countable G := hG.to_subtype
  let C := ⋃ (g : G) (h : G), range (fun q : ℚ => g.val q-h.val q)
  refine ⟨C,countable_iUnion fun _ => countable_iUnion fun _ => countable_range _,?_⟩
  intro S hS
  have hall := ae_all_iff.mpr fun g : G => ae_all_iff.mpr fun h : G =>
    analytic_graph_avoids (fun y => g.val y-h.val y) S hS
  filter_upwards [hall] with y hy g hg h hh hga hha hbad
  obtain ⟨q,hq⟩ := hy ⟨g,hg⟩ ⟨h,hh⟩ (hga.sub hha) hbad.1
  exact hbad.2 (mem_iUnion.mpr ⟨⟨g,hg⟩,mem_iUnion.mpr ⟨⟨h,hh⟩,⟨q,hq⟩⟩⟩)

#print axioms analytic_graph_differences
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
