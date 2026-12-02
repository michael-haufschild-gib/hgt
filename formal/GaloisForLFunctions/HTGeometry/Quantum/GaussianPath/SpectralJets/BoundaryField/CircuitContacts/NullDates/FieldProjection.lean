import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.PhaseTests

/-! # Conditional phase-polynomial exclusion over a null set of dates -/

open Polynomial Set Filter MeasureTheory Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
noncomputable section
variable {J : Type*} [Fintype J]

/-- A relative spectral phase at field y and date t. -/
def fieldPhaseValue (w : J→ℝ→ℝ) (t y : ℝ) (i : J) : ℂ :=
  Complex.exp ((-Complex.I*(t:ℂ))*(w i y:ℂ))

private def phaseTest (w : J→ℝ→ℝ) (p : MvPolynomial J ℂ[X]) (u : ℝ×ℝ) :=
  p.eval₂ (Polynomial.evalRingHom (u.2:ℂ)) (fieldPhaseValue w u.1 u.2)

omit [Fintype J] in
private theorem analytic_phase_test (w : J→ℝ→ℝ) (p : MvPolynomial J ℂ[X]) (t y : ℝ)
    (hw : ∀ i, AnalyticAt ℝ (w i) y) : AnalyticAt ℝ (phaseTest w p) (t,y) := by
  have hcast : AnalyticAt ℝ (fun u : ℝ×ℝ => (u.2:ℂ)) (t,y) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).analyticAt _
  have hc (q : ℂ[X]) : AnalyticAt ℝ (fun u : ℝ×ℝ => q.eval (u.2:ℂ)) (t,y) := by
    have hq : AnalyticAt ℂ (fun z => q.eval z) (y:ℂ) :=
      Differentiable.analyticAt (fun _ => q.differentiableAt) _
    exact hq.restrictScalars.comp (f:=fun u : ℝ×ℝ => (u.2:ℂ)) hcast
  have htime : AnalyticAt ℝ (fun u : ℝ×ℝ => (u.1:ℂ)) (t,y) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).analyticAt _
  have hI : AnalyticAt ℝ (fun _ : ℝ×ℝ => -Complex.I) (t,y) := analyticAt_const
  have hz (i : J) : AnalyticAt ℝ (fun u : ℝ×ℝ => fieldPhaseValue w u.1 u.2 i) (t,y) := by
    have hr : AnalyticAt ℝ (fun u : ℝ×ℝ => w i u.2) (t,y) :=
      (hw i).comp (f:=Prod.snd) analyticAt_snd
    have hgap : AnalyticAt ℝ (fun u : ℝ×ℝ => (w i u.2:ℂ)) (t,y) :=
      (Complex.ofRealCLM.analyticAt _).comp (f:=fun u : ℝ×ℝ => w i u.2) hr
    exact analyticAt_cexp.restrictScalars.comp
      (f:=fun u : ℝ×ℝ => (-Complex.I*(u.1:ℂ))*(w i u.2:ℂ)) ((hI.mul htime).mul hgap)
  change AnalyticAt ℝ (fun z : ℝ×ℝ => p.eval₂ (Polynomial.evalRingHom (z.2:ℂ)) (fieldPhaseValue w z.1 z.2)) (t,y)
  induction p using MvPolynomial.induction_on with
  | C q => simpa only [MvPolynomial.eval₂_C,Polynomial.coe_evalRingHom] using hc q
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact hp.mul (hz i)

/-- At a regular field, analytic algebraic germs for the energy gaps
and nonconstant integral actions imply that every nonzero polynomial
test is nontrivial in each fixed nonzero time slice. -/
theorem null_times_phase_test (w : J→ℝ→ℝ) (S : Set ℝ) (hS : volume S=0)
    (hreg : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), (∀ i, AnalyticAt ℝ (w i) y) ∧
      ∀ t : ℝ, t≠0 → ∃ g : J→ℂ→ℂ, ∃ hg : ∀ i, AnalyticAt ℂ (g i) 0,
        (∀ i, IsAlgebraic (RatFunc ℂ) (ofMero (g i) (hg i).meromorphicAt)) ∧
        (∀ m : J→ℤ, m≠0 → ∀ c : ℂ, ¬((fun z => ∑ i, (m i:ℂ)*g i z) =ᶠ[𝓝[≠] 0] fun _ => c)) ∧
        ∀ᶠ v : ℝ in 𝓝 0, ∀ i, g i v=(-Complex.I*(t:ℂ))*(w i (y+v):ℂ))
    (p : MvPolynomial J ℂ[X]) (hp : p≠0) :
    ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ∀ t∈S, t≠0 →
      p.eval₂ (Polynomial.evalRingHom (y:ℂ)) (fieldPhaseValue w t y)≠0 := by
  have hn := complex_test_null_dates (phaseTest w p) S hS
  filter_upwards [hreg,measure_eq_zero_iff_ae_notMem.mp hn] with y ⟨hw,hgerm⟩ hy t ht ht0
  intro hzero
  apply hy
  refine ⟨(t,y),⟨ht,analytic_phase_test w p t y hw,hzero,?_⟩,rfl⟩
  obtain ⟨g,hg,ha,hd,hval⟩ := hgerm t ht0
  have hnear := (translated_phase_escape g hg ha hd p hp y).and_eventually hval
  by_contra h
  have hall : ∀ᶠ u in 𝓝 y, phaseTest w p (t,u)=0 := by simpa only [not_frequently,not_not] using h
  have hshift : Tendsto (fun v : ℝ => y+v) (𝓝 0) (𝓝 y) := by
    have hc : Continuous (fun v : ℝ => y+v) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0:ℝ)
  obtain ⟨v,⟨hv,hg'⟩,hz⟩ := (hnear.and_eventually (hshift.eventually hall)).exists
  apply hv
  have hfun : (fun i => Complex.exp (g i v))=fieldPhaseValue w t (y+v) :=
    funext fun i => congrArg Complex.exp (hg' i)
  rw [hfun]
  exact hz

#print axioms null_times_phase_test
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
