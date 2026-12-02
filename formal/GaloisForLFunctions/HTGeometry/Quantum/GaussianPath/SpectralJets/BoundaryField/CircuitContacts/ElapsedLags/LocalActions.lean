import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.Secants
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.FieldActions

/-! # Nonconstant phase actions at lags outside the rational secants -/

open Filter Topology Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
noncomputable section

/-- Restrict a constant holomorphic action to the real field line and
translate its germ back to the sampled field. -/
theorem constant_real_action {κ d y : ℝ} (a u : ℝ→ℝ)
    {F : ℂ→ℂ} (hF : ContinuousAt F 0)
    (hr : ∀ᶠ v : ℝ in 𝓝 0, F v= -Complex.I*(((κ/a (y+v)-d)*u (y+v):ℝ):ℂ))
    {c : ℂ} (he : F =ᶠ[𝓝[≠] 0] fun _ => c) :
    ∀ᶠ z in 𝓝 y, (κ/a z-d)*u z= -c.im := by
  have hfull := (hF.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp he
  have hcast : Tendsto (fun v : ℝ => (v:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0
  have hh : ∀ᶠ v : ℝ in 𝓝 0, (κ/a (y+v)-d)*u (y+v)= -c.im := by
    filter_upwards [hr,hfull.comp_tendsto hcast] with v hv hc
    change F (v:ℂ)=c at hc
    rw [←hc,hv]
    simp only [neg_mul,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,neg_neg]
  have hshift : Tendsto (fun z : ℝ => z-y) (𝓝 y) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => z-y) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto y
  filter_upwards [hshift.eventually hh] with z hz
  change (κ/a (y+(z-y))-d)*u (y+(z-y))= -c.im at hz
  rwa [show y+(z-y)=z by ring] at hz

#print axioms constant_real_action
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
