import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.LineCoefficients
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.PhysicalLines
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.SeparatingLines
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.ClockExtension

/-! # No open graph of nonzero dates can lose two independent phases -/

open Topology Set Metric Filter Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section
variable {n d : ℕ} {P : Fin n → Matrix (Fin (d+2)) (Fin (d+2)) ℂ}

/-- The physical phase relative to the first sorted energy. -/
def relativeReading (hP : ∀ i, (P i).IsHermitian) (x : Fin n → ℝ) (t : ℝ) (j : Fin (d+1)) :=
  Complex.exp ((-Complex.I*(t:ℂ))*((sortedEnsembleSpectrum hP x j.succ:ℂ)-sortedEnsembleSpectrum hP x 0))

/-- On every analytic graph of nonzero times in the simple spectrum,
some subfamily passes its assigned nonzero polynomial test. -/
theorem phase_test_on_graph (hd : 0<d) (hP : ∀ i, (P i).IsHermitian)
    (hs : SpectrumEscapesRealRelations (range (spectralEnsembleMatrix P)))
    (p : (Fin d → Fin (d+1)) → MvPolynomial (Fin d) (MvPolynomial (Fin n) ℂ))
    (g : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) {r : ℝ} (hr : 0<r)
    (hg : AnalyticOnNhd ℝ g (ball z r)) (hsimple : ball z r⊆simpleEnsembleLocus hP)
    (ht : ∀ x∈ball z r, g x≠0) (hp : ∀ x∈ball z r, ∀ σ, (p σ).map (couplingEval x)≠0) :
    ∃ x∈ball z r, ∃ σ, (p σ).eval₂ (couplingEval x) (relativeReading hP x (g x) ∘ σ)≠0 := by
  obtain ⟨x,hx,y,hy,hstart,hsep⟩ := separating_endpoints hP hs isOpen_ball ⟨z,mem_ball_self hr⟩ hsimple
  let line (u : ℝ) := x+u • (y-x)
  have h0 : line 0=x := by simp [line]
  have ha : AnalyticAt ℝ line 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hg' : AnalyticAt ℝ (fun u => g (line u)) 0 := (hg _ (h0 ▸ hx)).comp ha
  obtain ⟨G,hG,hreal⟩ := holomorphic_clock hg'
  let clock (u : ℂ) := -Complex.I*G u
  have hclock : AnalyticAt ℂ clock 0 := analyticAt_const.mul hG
  have hc₀ : clock 0≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by
    rw [show G 0=(g x:ℂ) by simpa only [Complex.ofReal_zero,h0] using hreal.self_of_nhds]
    exact Complex.ofReal_ne_zero.mpr (ht x hx))
  have hseg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) := hsimple ((convex_ball z r).add_smul_sub_mem hx hy hu)
  obtain ⟨σ,f,hf,hind,hval⟩ := physical_line_phases hd hP x y clock hclock hc₀ hseg hstart hsep
  have hit := coupling_test_frequently x y f hf hind (p σ) (hp x hx σ)
  have hin : ∀ᶠ u : ℝ in 𝓝 0, line u∈ball z r := ha.continuousAt (isOpen_ball.mem_nhds (h0 ▸ hx))
  obtain ⟨u,hu,hball,hline,hG'⟩ := (hit.and_eventually (hin.and (hval.and hreal))).exists
  refine ⟨line u,hball,σ,?_⟩
  have he : (fun j => f j u)=relativeReading hP (line u) (g (line u)) ∘ σ := by
    funext j
    simpa only [relativeReading,Function.comp_apply,clock,hG',line] using hline j
  rwa [←he]

#print axioms phase_test_on_graph
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
