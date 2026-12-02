import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.MatrixContacts

/-! # Persistence of a rational circuit-distance level along analytic date graphs -/

open Matrix Set Filter Topology MeasureTheory Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open PhaseBoundary.FiniteCertificates
open private analytic_entry_test from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.DateBranches.MatrixContacts
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

/-- At almost every parameter, an analytic test which vanishes there
vanishes throughout a neighborhood. Nonconstant zero germs are isolated. -/
private theorem ae_zero_germ (f : ℝ→ℝ) :
    ∀ᵐ y : ℝ ∂volume, AnalyticAt ℝ f y → f y=0 → ∀ᶠ x in 𝓝 y, f x=0 := by
  let F (z : ℝ×ℝ) := f z.2
  have hm := horizontal_zero_projection F ({0}:Set ℝ) (measure_singleton _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm] with y hy ha hz
  by_contra hn
  have hf : ∃ᶠ x in 𝓝 y, f x≠0 := fun he => hn (he.mono fun _ hx => not_not.mp hx)
  exact hy ⟨(0,y),⟨rfl,ha.comp (f:=Prod.snd) analyticAt_snd,hz,hf⟩,rfl⟩

/-- For a countable family of time graphs, every positive rational
circuit-distance equality reached on an analytic graph persists on that
graph locally, outside one null set of fields for all budgets and heights. -/
theorem stable_graph_levels {N : ℕ} (U : ℝ×ℝ→Reg N) (hU : ∀ p, AnalyticAt ℝ U p)
    (G : Set (ℝ→ℝ)) (hG : G.Countable) :
    ∀ᵐ y : ℝ ∂volume, ∀ g∈G, AnalyticAt ℝ g y → ∀ (s : ℕ) (r : ℚ), 0<(r:ℝ) →
      let d (x : ℝ) := infDist (U (x,g x)) (phaseCircuitMatrixImageAtMost N s)
      d y=(r:ℝ) → ∀ᶠ x in 𝓝 y, d x=(r:ℝ) := by
  classical
  letI : Countable G := hG.to_subtype
  letI : Countable (EntryPolynomial N ℚ) := AddMonoidAlgebra.coeff_injective.countable
  let test (g : ℝ→ℝ) (p : EntryPolynomial N ℚ) (x : ℝ) := entryEval (Rat.castHom ℝ) (U (x,g x)) p
  have analytic (g : ℝ→ℝ) (p : EntryPolynomial N ℚ) (x : ℝ) (hg : AnalyticAt ℝ g x) :
      AnalyticAt ℝ (test g p) x :=
    (analytic_entry_test U p (hU (x,g x))).comp (f:=fun u => (u,g u)) (analyticAt_id.prod hg)
  have hall := ae_all_iff.mpr fun g : G => ae_all_iff.mpr fun p : EntryPolynomial N ℚ =>
    ae_zero_germ (test g.val p)
  filter_upwards [hall] with y hy g hg hga s r hr d hd
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hga.eventually_analyticAt
  let a := y-ε/2
  let b := y+ε/2
  have hay : a<y := sub_lt_self _ (half_pos hε)
  have hyb : y<b := lt_add_of_pos_right _ (half_pos hε)
  let c (x : ℝ) := max a (min b x)
  have hcm (x) : c x∈Icc a b := ⟨le_max_left ..,max_le (hay.trans hyb).le (min_le_left ..)⟩
  have hstable : c=ᶠ[𝓝 y] id := by
    filter_upwards [Ioo_mem_nhds hay hyb] with x hx
    exact (congrArg (max a) (min_eq_right hx.2.le)).trans (max_eq_right hx.1.le)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have ha (x) (hx : x∈Icc a b) : AnalyticAt ℝ g x := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp only [a,b,mem_Icc] at hx
    constructor <;> linarith only [hx.1,hx.2,hε]
  let V (x : ℝ) := U (c x,g (c x))
  have hV : Continuous V := continuous_iff_continuousAt.mpr fun x =>
    (hU _).continuousAt.comp (hc.continuousAt.prodMk ((ha _ (hcm x)).continuousAt.comp hc.continuousAt))
  let D (x : ℝ) := infDist (V x) (phaseCircuitMatrixImageAtMost N s)
  have hcont : Continuous D := (continuous_infDist_pt _).comp hV
  have heq : D=ᶠ[𝓝 y] d := hstable.mono fun x hx => by
    change infDist (U (c x,g (c x))) _=infDist (U (x,g x)) _
    rw [show c x=x from hx]
  have hDy : D y=(r:ℝ) := heq.eq_of_nhds.trans hd
  by_contra hnot
  have hfreq : ∃ᶠ x in 𝓝 y, d x≠(r:ℝ) := fun he => hnot (he.mono fun _ hx => not_not.mp hx)
  have hf : ∃ᶠ x in 𝓝 y, D x≠(r:ℝ) :=
    (hfreq.and_eventually heq).mono fun _ h hn => h.1 (h.2.symm.trans hn)
  have hpos : ∀ᶠ x in 𝓝 y, 0<D x :=
    hcont.continuousAt.eventually (lt_mem_nhds (hr.trans_eq hDy.symm))
  have hcl : y∈closure {x | 0<D x ∧ D x≠(r:ℝ)} :=
    mem_closure_iff_frequently.mpr ((hf.and_eventually hpos).mono fun _ h => ⟨h.2,h.1⟩)
  obtain ⟨F,hF,hw⟩ := matrix_level_equations (Rat.castHom ℝ) V hV s r
  obtain ⟨p,hp,hz⟩ := hw y hDy hcl
  have hcy : c y=y := hstable.eq_of_nhds
  change test g p (c y)=0 at hz
  rw [hcy] at hz
  have hzero := hy (⟨g,hg⟩ : G) p (analytic g p y hga) hz
  have ho : AnalyticOnNhd ℝ (test g p) (Icc a b) := fun x hx => analytic g p x (ha x hx)
  obtain ⟨w,hw⟩ := hF p hp
  exact hw (ho.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    ⟨hay.le,hyb.le⟩ hzero (hcm w))

#print axioms stable_graph_levels
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
