import GaloisForLFunctions.HTGeometry.RealAnalyticImplicit
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.LocalZeros

/-! # Projecting analytic date constraints to the physical parameters -/

open Filter Topology Set MeasureTheory Metric ContinuousLinearMap
open scoped ContDiff
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section
private abbrev Parameters (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

/-- Near a zero transverse in time, its time coordinate agrees with
one real-analytic function of all the physical parameters. -/
private theorem date_chart {f : Parameters n × ℝ → ℝ} {p : Parameters n × ℝ}
    (hf : AnalyticAt ℝ f p) (hz : f p=0) (ht : fderiv ℝ f p (0,1)≠0) :
    ∃ g : Parameters n → ℝ, ∀ᶠ q in 𝓝 p, AnalyticAt ℝ g q.1 ∧ (f q=0 → g q.1=q.2) := by
  have h : ContDiffAt ℝ ω f p := hf.contDiffAt
  have hi : (fderiv ℝ f p ∘L (.inr ℝ (Parameters n) ℝ)).IsInvertible :=
    clm_invertible_of_apply_one_ne_real (by simpa using ht)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let g := h.implicitFunction hω hi
  have hg : AnalyticAt ℝ g p.1 := (h.contDiffAt_implicitFunction hω hi).analyticAt
  refine ⟨g,?_⟩
  filter_upwards [continuousAt_fst.tendsto hg.eventually_analyticAt,
    h.eventually_apply_eq_iff_implicitFunction hω hi] with q hq he
  exact ⟨hq,fun hzero => he.mp (hzero.trans hz.symm)⟩

/-- An analytic incidence test with no analytic graph of zeros on an
open ball has null parameter projection on every transverse date stratum.
The transverse equation can be a time derivative of the original test. -/
theorem transverse_projection_null {U : Set (Parameters n × ℝ)} (hU : IsOpen U)
    (Q : Parameters n × ℝ → ℂ) (hQ : AnalyticOnNhd ℝ Q U)
    (hgerm : ∀ (g : Parameters n → ℝ) (x : Parameters n) (r : ℝ), 0<r →
      AnalyticOnNhd ℝ g (ball x r) → (∀ y∈ball x r, (y,g y)∈U) →
      ∃ y∈ball x r, Q (y,g y)≠0) (f : Parameters n × ℝ → ℝ) :
    volume (Prod.fst '' {p∈U | Q p=0 ∧ AnalyticAt ℝ f p ∧ f p=0 ∧ fderiv ℝ f p (0,1)≠0})=0 := by
  classical
  let S := {p∈U | Q p=0 ∧ AnalyticAt ℝ f p ∧ f p=0 ∧ fderiv ℝ f p (0,1)≠0}
  choose g hg using fun p : S => date_chart p.property.2.2.1 p.property.2.2.2.1 p.property.2.2.2.2
  let V (i : S) := {x | AnalyticAt ℝ (g i) x ∧ (x,g i x)∈U}
  have hV (i : S) : IsOpen (V i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hpair := continuousAt_id.prodMk hx.1.continuousAt
    exact hx.1.eventually_analyticAt.and (hpair (hU.mem_nhds hx.2))
  have hnull (i : S) : volume {x ∈ V i | Q (x,g i x)=0}=0 := by
    apply AlgebraicCurves.analytic_zero_null (hV i)
    · intro x hx
      exact (hQ _ hx.2).comp (f:=fun z : Parameters n => (z,g i z)) (analyticAt_id.prod hx.1)
    · intro x _ r hr hball
      exact hgerm (g i) x r hr (fun y hy => (hball hy).1) (fun y hy => (hball hy).2)
  let O (p : S) := {q : Parameters n × ℝ | AnalyticAt ℝ (g p) q.1 ∧ (f q=0 → g p q.1=q.2)}
  obtain ⟨J,hJ,hcov⟩ := (IsLindelof.of_coe (s:=S)).elim_nhds_subcover'
    (fun p hp => O ⟨p,hp⟩) (fun p hp => hg ⟨p,hp⟩)
  letI : Countable J := hJ.to_subtype
  apply measure_mono_null (t:=⋃ i : J, {x ∈ V i.val | Q (x,g i.val x)=0}) _ (measure_iUnion_null fun i => hnull i.val)
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hq)
  obtain ⟨hj,hchart⟩ := mem_iUnion.mp hi
  have he := hchart.2 hq.2.2.2.1
  refine mem_iUnion.mpr ⟨⟨i,hj⟩,⟨hchart.1,?_⟩,?_⟩
  · simpa only [he,Prod.mk.eta] using hq.1
  · simpa only [he,Prod.mk.eta] using hq.2.1

#print axioms transverse_projection_null
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
