import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.HorizontalZeros

/-! # Countably many time graphs for finite-order contact equations -/

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open private analytic_partial next_partial from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.HorizontalZeros
noncomputable section

/-- Here the first coordinate is the unrevealed coupling, the second the date. -/
private theorem regular_time_graph {f : ℝ×ℝ→ℝ} {p : ℝ×ℝ} (hf : AnalyticAt ℝ f p)
    (hzero : f p=0) (hder : (fderiv ℝ f p) (0,1)≠0) :
    ∃ g : ℝ→ℝ, ∀ᶠ q in 𝓝 p, AnalyticAt ℝ g q.1 ∧ (f q=0 → g q.1=q.2) := by
  have h : ContDiffAt ℝ ω f p := hf.contDiffAt
  have hi : (fderiv ℝ f p ∘L (.inr ℝ ℝ ℝ)).IsInvertible :=
    clm_invertible_of_apply_one_ne_real (by simpa using hder)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let g := h.implicitFunction hω hi
  have hg : AnalyticAt ℝ g p.1 := (h.contDiffAt_implicitFunction hω hi).analyticAt
  refine ⟨g,?_⟩
  filter_upwards [continuousAt_fst.tendsto hg.eventually_analyticAt,h.eventually_apply_eq_iff_implicitFunction hω hi]
    with q hq he
  exact ⟨hq,fun hz => he.mp (hz.trans hzero.symm)⟩

private theorem regular_time_graphs (f : ℝ×ℝ→ℝ) :
    ∃ G : Set (ℝ→ℝ), G.Countable ∧ ∀ p : ℝ×ℝ, AnalyticAt ℝ f p → f p=0 →
      (fderiv ℝ f p) (0,1)≠0 → ∃ g∈G, AnalyticAt ℝ g p.1 ∧ g p.1=p.2 := by
  classical
  let Z := {p : ℝ×ℝ | AnalyticAt ℝ f p ∧ f p=0 ∧ (fderiv ℝ f p) (0,1)≠0}
  choose g hg using fun p : Z => regular_time_graph p.property.1 p.property.2.1 p.property.2.2
  let U (p : Z) := {q : ℝ×ℝ | AnalyticAt ℝ (g p) q.1 ∧ (f q=0 → g p q.1=q.2)}
  obtain ⟨I,hI,hcover⟩ := (IsLindelof.of_coe (s:=Z)).elim_nhds_subcover'
    (fun p hp => U ⟨p,hp⟩) (fun p hp => hg ⟨p,hp⟩)
  letI : Countable I := hI.to_subtype
  refine ⟨range (fun i : I => g i.val),countable_range _,?_⟩
  intro p hf hz hd
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover (show p∈Z from ⟨hf,hz,hd⟩))
  obtain ⟨hi,hu⟩ := mem_iUnion.mp hj
  exact ⟨g j,⟨⟨j,hi⟩,rfl⟩,hu.1,hu.2 hz⟩

/-- A countable collection of analytic time graphs covers every zero
where the time slice is not identically zero near the date. -/
theorem finite_order_time_graphs (f : ℝ×ℝ→ℝ) :
    ∃ G : Set (ℝ→ℝ), G.Countable ∧ ∀ (y t : ℝ), AnalyticAt ℝ f (y,t) → f (y,t)=0 →
      (∃ᶠ u in 𝓝 t, f (y,u)≠0) → ∃ g∈G, AnalyticAt ℝ g y ∧ g y=t := by
  choose G hG hcover using fun n : ℕ => regular_time_graphs (fieldPartial n f)
  refine ⟨⋃ n, G n,countable_iUnion hG,?_⟩
  intro y t hf hz hn
  let F (u : ℝ) := f (y,u)
  have ha : AnalyticAt ℝ F t := hf.comp (analyticAt_const.prod analyticAt_id)
  have hord : analyticOrderAt F t≠⊤ := fun h => hn ((analyticOrderAt_eq_top.mp h).mono fun _ hu => not_not.mpr hu)
  obtain ⟨m,he⟩ := ENat.ne_top_iff_exists.mp hord
  have hj := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp he.symm
  cases m with
  | zero => exact False.elim (hj.2 (by simpa only [iteratedDeriv_zero,F] using hz))
  | succ m =>
    have hder : (fderiv ℝ (fieldPartial m f) (y,t)) (0,1)≠0 := by
      rw [next_partial (analytic_partial m hf).differentiableAt]
      exact hj.2
    obtain ⟨g,hg,hg',heq⟩ := hcover m (y,t) (analytic_partial m hf) (hj.1 m (Nat.lt_succ_self m)) hder
    exact ⟨g,mem_iUnion.mpr ⟨m,hg⟩,hg',heq⟩

#print axioms finite_order_time_graphs
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
