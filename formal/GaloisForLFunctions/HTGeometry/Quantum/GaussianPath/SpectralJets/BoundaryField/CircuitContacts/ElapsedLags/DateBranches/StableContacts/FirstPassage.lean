import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.StableContacts.GraphLevels
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin

/-! # Continuity of a recomputed first robust crossing -/

open Matrix Set Filter Topology MeasureTheory Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open private compact_time_projection from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin
noncomputable section

private def firstClosed {X : Type*} (Z : Set (X×ℝ)) (x : X) := sInf {t : ℝ | 0≤t ∧ (x,t)∈Z}

private theorem firstClosed_least {X : Type*} [TopologicalSpace X] {Z : Set (X×ℝ)} (hZ : IsClosed Z)
    (x : X) {a : ℝ} (ha : 0≤a) (hz : (x,a)∈Z) :
    IsLeast {t : ℝ | 0≤t ∧ (x,t)∈Z} (firstClosed Z x) := by
  have hc : IsClosed {t : ℝ | 0≤t ∧ (x,t)∈Z} :=
    isClosed_Ici.inter (hZ.preimage (continuous_const.prodMk continuous_id))
  have hb : BddBelow {t : ℝ | 0≤t ∧ (x,t)∈Z} := ⟨0,fun _ h => h.1⟩
  exact ⟨hc.csInf_mem ⟨a,ha,hz⟩ hb,fun _ h => csInf_le hb h⟩

/-- A nearby continuous contact bounds the first time from above.
Closedness excludes earlier contacts on every shorter compact interval. -/
private theorem continuous_first_of_graph {X : Type*} [TopologicalSpace X] {Z : Set (X×ℝ)}
    (hc : IsClosed Z) (g : X→ℝ) (y : X) (hg : ContinuousAt g y)
    (hpos : 0<g y) (hmin : IsLeast {t : ℝ | 0≤t ∧ (y,t)∈Z} (g y))
    (hz : ∀ᶠ x in 𝓝 y, (x,g x)∈Z) : ContinuousAt (firstClosed Z) y := by
  have hbase := (firstClosed_least hc y hpos.le hmin.1.2).unique hmin
  have hs : ∀ᶠ x in 𝓝 y, IsLeast {t : ℝ | 0≤t ∧ (x,t)∈Z} (firstClosed Z x) ∧
      firstClosed Z x≤g x := by
    filter_upwards [hz,hg.eventually (lt_mem_nhds hpos)] with x hx hpos'
    have hh := firstClosed_least hc x hpos'.le hx
    exact ⟨hh,hh.2 ⟨hpos'.le,hx⟩⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have hy : y∉{x : X | ∃ t∈Icc 0 b, (x,t)∈Z} := by
      rintro ⟨t,ht,hm⟩
      exact (hb.trans_eq hbase).not_ge ((hmin.2 ⟨ht.1,hm⟩).trans ht.2)
    filter_upwards [(compact_time_projection hc b).isOpen_compl.mem_nhds hy,hs] with x hx h
    exact lt_of_not_ge fun hle => hx ⟨firstClosed Z x,⟨h.1.1.1,hle⟩,h.1.1.2⟩
  · intro b hb
    filter_upwards [hs,hg.eventually (gt_mem_nhds (hbase.symm.trans_lt hb))] with x h hx
    exact h.2.trans_lt hx

/-- For almost every field setting, every first robust circuit crossing
of every positive rational level varies continuously with that field.
This includes contacts that only touch the level. -/
theorem matrix_first_crossing_continuous {N : ℕ}
    (U : ℝ×ℝ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU : ∀ p, AnalyticAt ℝ U p) :
    ∀ᵐ y : ℝ ∂volume, ∀ (s : ℕ) (r : ℚ), 0<(r:ℝ) →
      let d (x t : ℝ) := infDist (U (x,t)) (phaseCircuitMatrixImageAtMost N s)
      ∀ a>0, d y a=(r:ℝ) → (∀ t∈Ico 0 a, d y t<(r:ℝ)) →
        ContinuousAt (fun x => sInf {t : ℝ | 0≤t ∧ (r:ℝ)≤d x t}) y := by
  obtain ⟨G,hG,hgraph⟩ := matrix_contact_graphs U hU
  filter_upwards [stable_graph_levels U hU G hG] with y hstable s r hr
  intro d a ha hd hp
  obtain ⟨g,hg,hga,he⟩ := hgraph y s r 0 a ha hr hd (fun t ht => (hp t ⟨ht.1.le,ht.2⟩).ne)
  let Z := {p : ℝ×ℝ | (r:ℝ)≤d p.1 p.2}
  have hc : IsClosed Z := isClosed_le continuous_const
    ((continuous_infDist_pt _).comp (continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt))
  have hm : IsLeast {t : ℝ | 0≤t ∧ (y,t)∈Z} (g y) := by
    rw [he]
    exact ⟨⟨ha.le,hd.ge⟩,fun t ht => le_of_not_gt (fun h => (hp t ⟨ht.1,h⟩).not_ge ht.2)⟩
  have hval : d y (g y)=(r:ℝ) := by rw [he,hd]
  have hlocal := hstable g hg hga s r hr hval
  exact continuous_first_of_graph hc g y hga.continuousAt (ha.trans_eq he.symm) hm
    (hlocal.mono fun _ h => h.ge)

#print axioms matrix_first_crossing_continuous
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
