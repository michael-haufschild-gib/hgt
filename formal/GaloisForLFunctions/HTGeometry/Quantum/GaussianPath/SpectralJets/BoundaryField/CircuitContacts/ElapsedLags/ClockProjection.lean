import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FieldProjection

/-! # Projecting null sets of lags from a field-dependent spectral clock -/

open Set Filter MeasureTheory Topology Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open private phaseTest analytic_phase_test from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FieldProjection
noncomputable section

/-- In the coordinates (lag, field), the physical date is the closing clock
minus the lag. Finite-order horizontal zeros over a null set of lags
project to a null set of fields even if the closing clock varies. -/
theorem null_lags_phase_test {J : Type*} [Fintype J] (w : J→ℝ→ℝ) (τ : ℝ→ℝ)
    (S : Set ℝ) (hS : volume S=0) (p : MvPolynomial J ℂ[X]) (hp : p≠0)
    (hreg : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), AnalyticAt ℝ τ y ∧ (∀ i, AnalyticAt ℝ (w i) y) ∧
      ∀ d∈S, ∃ g : J→ℂ→ℂ, ∃ hg : ∀ i, AnalyticAt ℂ (g i) 0,
        (∀ i, IsAlgebraic (RatFunc ℂ) (ofMero (g i) (hg i).meromorphicAt)) ∧
        (∀ m : J→ℤ, m≠0 → ∀ c : ℂ, ¬((fun z => ∑ i, (m i:ℂ)*g i z) =ᶠ[𝓝[≠] 0] fun _ => c)) ∧
        ∀ᶠ v : ℝ in 𝓝 0, ∀ i, g i v=(-Complex.I*((τ (y+v)-d:ℝ):ℂ))*(w i (y+v):ℂ)) :
    ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ∀ d∈S,
      p.eval₂ (Polynomial.evalRingHom (y:ℂ)) (fieldPhaseValue w (τ y-d) y)≠0 := by
  let ψ (u : ℝ×ℝ) := (τ u.2-u.1,u.2)
  let f := phaseTest w p ∘ ψ
  have hn := complex_test_null_dates f S hS
  filter_upwards [hreg,measure_eq_zero_iff_ae_notMem.mp hn] with y ⟨hτ,hw,hgerm⟩ hy d hd
  intro hz
  have hτ' : AnalyticAt ℝ (fun u : ℝ×ℝ => τ u.2) (d,y) :=
    hτ.comp (f:=Prod.snd) analyticAt_snd
  have hc : AnalyticAt ℝ ψ (d,y) :=
    (hτ'.sub analyticAt_fst).prod analyticAt_snd
  apply hy
  refine ⟨(d,y),⟨hd,(analytic_phase_test w p (τ y-d) y hw).comp (f:=ψ) hc,hz,?_⟩,rfl⟩
  obtain ⟨g,hg,ha,hnc,hval⟩ := hgerm d hd
  have hnear := (translated_phase_escape g hg ha hnc p hp y).and_eventually hval
  by_contra hh
  have hall : ∀ᶠ u in 𝓝 y, f (d,u)=0 := by simpa only [not_frequently,not_not] using hh
  have hshift : Tendsto (fun v : ℝ => y+v) (𝓝 0) (𝓝 y) := by
    have hs : Continuous (fun v : ℝ => y+v) := continuous_const.add continuous_id
    simpa only [add_zero] using hs.tendsto (0:ℝ)
  obtain ⟨v,⟨hv,he⟩,hzero⟩ := (hnear.and_eventually (hshift.eventually hall)).exists
  apply hv
  have hfun : (fun i => Complex.exp (g i v))=fieldPhaseValue w (τ (y+v)-d) (y+v) :=
    funext fun i => congrArg Complex.exp (he i)
  rw [hfun]
  exact hzero

#print axioms null_lags_phase_test
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
