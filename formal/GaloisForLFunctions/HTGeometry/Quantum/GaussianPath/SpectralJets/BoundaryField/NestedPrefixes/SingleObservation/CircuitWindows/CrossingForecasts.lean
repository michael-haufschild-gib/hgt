import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FirstCrossing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw

/-! # Elapsed windows at the original crossing after revealing every other coupling -/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open SharpOccupation PrescribedTimes PrecisionReturns
noncomputable section

/-- A late delay may be forecast from all coefficients except the last
longitudinal field. The true first elapsed return misses the entire
forecast window, even though its own crossing uses the hidden field.
The first affordable wait starting at the forecast has both bounds. -/
theorem gaussian_original_crossing_forecasts :
    ∃ (C : ℕ) (T : ℕ→ℕ), ∀ t : ℕ → PathPauliDisorder → ℝ, (∀ k, Measurable (t k)) →
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
        let D := 2^K
        let P := nearHilbertContinuousCircuitBudget K
        let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let d := t k (eraseTerminal k ω)
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ u∈Ico 0 σ, orbitCircuitDistance H P u<9/80) ∧
          ((T k:ℝ)≤d → ∀ s≤P,
            firstVisit H σ s (1/10)-σ∉Icc d (d+(2:ℝ)^D) ∧
            firstVisit H (σ+d) s (1/10)-(σ+d)∈Ioc ((2:ℝ)^D) ((2:ℝ)^(D^C))) := by
  let x (k : ℕ) (ω : PathPauliDisorder) := fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)
  let o (k : ℕ) (ω : PathPauliDisorder) :=
    crossingOrigin (k+1) (nearHilbertContinuousCircuitBudget (k+3)) (9/80) (x k ω)
  have hm (k : ℕ) : Measurable (o k) :=
    (measurable_crossingOrigin ..).comp (gaussian_pauli_prefix_coordinates_law (k+1)).measurable
  obtain ⟨C,h⟩ := gaussian_exterior_first_wait
  obtain ⟨T,hT⟩ := h o hm
  obtain ⟨_,hc⟩ := gaussian_hilbert_first_crossing
  refine ⟨C,T,?_⟩
  intro t ht
  filter_upwards [hT t ht,hc] with ω hw hh
  filter_upwards [hw,hh] with k hlate hfirst
  intro K D P H d
  have hP : P≤D/(16*(K+1)) := by
    change 2^K/(64*(K+1))≤2^K/(16*(K+1))
    exact Nat.div_le_div_left (by omega) (by positivity)
  obtain ⟨σ,hpos,hcross,hpre,_⟩ := hfirst P hP
  have hgen : numberedGenerator (k+1) (x k ω)=H.val := numberedGenerator_shell _
  have hd (u : ℝ) : pathGateDistance (k+1) P (x k ω) u=orbitCircuitDistance H P u := by
    rw [pathGateDistance,hgen]; rfl
  have hor : o k ω=σ := crossingOrigin_eq_of_first hpos.le ((hd σ).trans hcross)
    (fun u hu => (hd u).trans_lt (hpre u hu))
  refine ⟨σ,hpos,hcross,hpre,?_⟩
  intro htime s hs
  have hwindow := hlate htime s hs
  change firstVisit H (o k ω+d) s (1/10)-(o k ω+d) ∈ _ at hwindow
  rw [hor] at hwindow
  refine ⟨?_,hwindow⟩
  intro hhit
  let v := firstVisit H σ s (1/10)
  have hfit := (firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10)).1.2
  change v-σ ∈ Icc d (d+(2:ℝ)^D) at hhit
  have hafter : σ+d≤v := by linarith only [hhit.1]
  have hmin := (firstVisit_isLeast H (σ+d) s (by norm_num : (0:ℝ)<1/10)).2 ⟨hafter,hfit⟩
  linarith only [hmin,hwindow.1,hhit.2]

#print axioms gaussian_original_crossing_forecasts
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
