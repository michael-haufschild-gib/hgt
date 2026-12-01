import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.Branches
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Parameter projection at multiple analytic contact dates -/

open Filter Topology Set MeasureTheory Metric
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section
private abbrev Params (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

private def partialTime (m : ℕ) (f : Params n × ℝ → ℝ) (p : Params n × ℝ) :=
  iteratedDeriv m (fun t => f (p.1,t)) p.2

private theorem next_time {f : Params n × ℝ → ℝ} {p : Params n × ℝ} {m : ℕ}
    (h : DifferentiableAt ℝ (partialTime m f) p) :
    fderiv ℝ (partialTime m f) p (0,1) = partialTime (m+1) f p := by
  have he : HasDerivAt (fun t : ℝ => (p.1,t)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id _)
  change _ = iteratedDeriv (m+1) (fun t => f (p.1,t)) p.2
  rw [iteratedDeriv_succ]
  exact (h.hasFDerivAt.comp_hasDerivAt p.2 he).deriv.symm

private theorem analytic_time {f : Params n × ℝ → ℝ} (m : ℕ) {p : Params n × ℝ}
    (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ (partialTime m f) p := by
  induction m generalizing p with
  | zero =>
    have he : partialTime 0 f=f := funext fun _ => by simp only [partialTime,iteratedDeriv_zero]
    rwa [he]
  | succ m ih =>
    have hm := ih hf
    have ha := ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Params n × ℝ)).analyticAt _).comp hm.fderiv
    apply ha.congr
    filter_upwards [hm.eventually_analyticAt] with q hq
    exact next_time hq.differentiableAt

/-- A common analytic incidence projects to a null parameter set if
it contains no open analytic graph and one of its scalar equations
has a nonzero germ in time. No simplicity of the time root is needed. -/
theorem incidence_projection_null {U : Set (Params n × ℝ)} (hU : IsOpen U)
    (Q : Params n × ℝ → ℂ) (hQ : AnalyticOnNhd ℝ Q U)
    (hgerm : ∀ (g : Params n → ℝ) (x : Params n) (r : ℝ), 0<r →
      AnalyticOnNhd ℝ g (ball x r) → (∀ y∈ball x r, (y,g y)∈U) →
      ∃ y∈ball x r, Q (y,g y)≠0) (f : Params n × ℝ → ℝ) :
    volume (Prod.fst '' {p∈U | Q p=0 ∧ AnalyticAt ℝ f p ∧ f p=0 ∧
      ∃ᶠ t in 𝓝 p.2, f (p.1,t)≠0})=0 := by
  let B (m : ℕ) := {p∈U | Q p=0 ∧ AnalyticAt ℝ (partialTime m f) p ∧
    partialTime m f p=0 ∧ fderiv ℝ (partialTime m f) p (0,1)≠0}
  have hn (m : ℕ) : volume (Prod.fst '' B m)=0 := transverse_projection_null hU Q hQ hgerm _
  apply measure_mono_null (t:=⋃ m, Prod.fst '' B m) _ (measure_iUnion_null hn)
  rintro _ ⟨p,⟨hp,hQp,hf,hz,hpos⟩,rfl⟩
  let g (t : ℝ) := f (p.1,t)
  have hg : AnalyticAt ℝ g p.2 := hf.comp (analyticAt_const.prod analyticAt_id)
  have hm : analyticOrderAt g p.2≠⊤ := fun h => hpos ((analyticOrderAt_eq_top.mp h).mono
    fun t ht => not_not.mpr ht)
  obtain ⟨m,he⟩ := ENat.ne_top_iff_exists.mp hm
  have hj := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mp he.symm
  cases m with
  | zero => exact False.elim (hj.2 (by simpa only [iteratedDeriv_zero,g] using hz))
  | succ m =>
    refine mem_iUnion.mpr ⟨m,p,⟨hp,hQp,analytic_time m hf,hj.1 m (Nat.lt_succ_self m),?_⟩,rfl⟩
    rw [next_time (analytic_time m hf).differentiableAt]
    exact hj.2

#print axioms incidence_projection_null
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
