import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.GraphProjection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.SeparatingActions
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.LagClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.LinePhases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.JointTests

/-! # Null projection of an algebraic lag satisfying a crossing phase test -/

open Set Filter MeasureTheory Topology Metric Finset Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AlgebraicTimes DifferentialPhases.AnalyticDates
open private analytic_coupling from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.JointTests
noncomputable section

/-- The proposed crossing is the closing winding time minus a lag. -/
def lagPhase {k : ℕ} (a : Levels k → ℤ) (κ : ℝ) (i : Levels k) (χ : ℂ)
    (x : Couplings k) (t : ℝ) (j : {u // u≠i}) : ℂ :=
  let E := sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) x
  Complex.exp (χ*((κ/rowValue a x-t:ℝ):ℂ)*((E j.val:ℂ)-(E i:ℂ)))

/-- A polynomial for the lag and a surviving polynomial for the anchored
phases have no joint root off a null set of disorder vectors, provided
the closing gap times the lag is transcendental. -/
theorem lag_phase_test_null {k : ℕ} (a : Levels k → ℤ) (ha : ∑ i, a i=0)
    (κ : ℝ) (hκ : Transcendental ℚ κ) (i : Levels k) (j₀ : {j // j≠i}) (χ : ℂ) (hχ : χ≠0)
    (q : (Parameters (Fintype.card (ChainLabel (k+3))))[X])
    (p : MvPolynomial {j // j≠i} (MvPolynomial (Fin (Fintype.card (ChainLabel (k+3)))) ℂ)) :
    volume (Prod.fst '' {u : Couplings k × ℝ | u.1∈regularRows a a ∧
      timeValue q.derivative u≠0 ∧ timeValue q u=0 ∧ Transcendental ℚ (rowValue a u.1*u.2) ∧
      p.map (couplingEval u.1)≠0 ∧ p.eval₂ (couplingEval u.1) (lagPhase a κ i χ u.1 u.2)=0})=0 := by
  let W := {u : Couplings k × ℝ | u.1∈regularRows a a ∧ timeValue q.derivative u≠0}
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    exact Filter.Eventually.and (continuous_fst.continuousAt ((isOpen_regularRows a a).mem_nhds hu.1))
      ((analytic_timeValue q.derivative u).continuousAt.eventually_ne hu.2)
  let G (u : Couplings k × ℝ) := p.eval₂ (couplingEval u.1) (lagPhase a κ i χ u.1 u.2)
  have hG : AnalyticOnNhd ℝ G W := by
    intro u hu
    have he (j : Levels k) := (Complex.ofRealCLM.analyticAt _).comp
      ((analyticAt_sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) hu.1.1 j).comp (f:=Prod.fst) analyticAt_fst)
    have hconst : AnalyticAt ℝ (fun _ : Couplings k × ℝ => κ) u := analyticAt_const
    have hc := (Complex.ofRealCLM.analyticAt _).comp ((hconst.div
      ((row_analytic a hu.1.1).comp (f:=Prod.fst) analyticAt_fst) hu.1.2.1).sub analyticAt_snd)
    have hp (j : {u // u≠i}) : AnalyticAt ℝ (fun u : Couplings k × ℝ => lagPhase a κ i χ u.1 u.2 j) u :=
      analyticAt_cexp.restrictScalars.comp ((analyticAt_const.mul hc).mul ((he j.val).sub (he i)))
    have test (s : MvPolynomial {u // u≠i} (MvPolynomial (Fin (Fintype.card (ChainLabel (k+3)))) ℂ)) :
        AnalyticAt ℝ (fun u : Couplings k × ℝ => s.eval₂ (couplingEval u.1) (lagPhase a κ i χ u.1 u.2)) u := by
      induction s using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.eval₂_C]; exact (analytic_coupling c u.1).comp (f:=Prod.fst) analyticAt_fst
      | add p s hp hs => simp only [MvPolynomial.eval₂_add]; exact hp.add hs
      | mul_X p j hp' => simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]; exact hp'.mul (hp j)
    exact test p
  apply graph_projection_null ho (fun u hu => ⟨hu.1,hu.2.1⟩) (fun u _ => analytic_timeValue q u) hG
  · rintro ⟨x,t⟩ ⟨_,hd,hq,_,_,hz⟩
    exact ⟨hq,(timeValue_vertical q x t).trans_ne hd,hz⟩
  intro x t hz f he r hr hf hrow
  have hx := mem_ball_self (x:=x) hr
  have hs := fun y (hy : y∈ball x r) => (hrow y hy).1.1.1
  have hne := fun y (hy : y∈ball x r) => (hrow y hy).1.1.2.1
  obtain ⟨y,hy,hy'⟩ := lag_separating_endpoint a ha κ hκ f i x r hr (fun _ hy => hs _ hy) hne hf q
    (fun y hy => ⟨(hrow y hy).2,(hrow y hy).1.2⟩) (he.symm ▸ hz.2.2.2.1)
  let T (y : Couplings k) := κ/rowValue a y-f y
  have seg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) := (convex_ball x r).add_smul_sub_mem hx hy hu
  have hT (y) (hy : y∈ball x r) : AnalyticAt ℝ T y :=
    (analyticAt_const.div (row_analytic a (hs y hy)) (hne y hy)).sub (hf y hy)
  obtain ⟨g,hg,hgm,hgr⟩ := lag_clock_germ a κ x y q f (hs x hx) (hne x hx) (hf x hx)
    (Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun v hv => (hrow v hv).2) (hrow x hx).1.2
  obtain ⟨l,hl,hi,hlr⟩ := clock_line_phases T x y i j₀ χ hχ (fun u hu => hs _ (seg u hu))
    (fun u hu => hT _ (seg u hu)) g hg hgm hgr hy'
  have hit := coupling_test_frequently x y l hl hi p hz.2.2.2.2.1
  have hL : AnalyticAt ℝ (fun u : ℝ => x+u • (y-x)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hin : ∀ᶠ u : ℝ in 𝓝 0, x+u • (y-x)∈ball x r := hL.continuousAt
    (isOpen_ball.mem_nhds (by simpa only [zero_smul,add_zero] using hx))
  obtain ⟨s,hh,hb,hr'⟩ := (hit.and_eventually (hin.and hlr)).exists
  have heq : (fun j => l j s)=lagPhase a κ i χ (x+s • (y-x)) (f (x+s • (y-x))) := _root_.funext hr'
  exact ⟨_,hb,by simpa only [G,heq] using hh⟩

#print axioms lag_phase_test_null
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
