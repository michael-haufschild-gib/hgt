import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PhysicalHorizon
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.LocalEcho.WindowMeasure

/-! # Short-circuit occupation on intervals at arbitrary origins -/

open Filter Set MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- In any interval of length L, all low-cost visits together occupy
at most one inverse-size cluster per superlinear exclusion length,
with one further cluster for the endpoints of the interval. -/
theorem gaussian_aggregate_occupation :
    ∃ κ>0, ∃ A>0, ∃ δ>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ (s : ℕ) (e : ℝ), (2*s:ℕ)≤κ*K → e≤1/8 →
        let V := {t : ℝ | HasProjectiveCircuitApproximation (n+2) e s (unitaryEvolution H t)}
        ∀ a L : ℝ, 0≤L → volume.real (V∩Icc a (a+L))≤(1+L/(δ*aggregateSeamHorizon K))*(A/K) := by
  obtain ⟨κ,hκ,A,hA,δ,hδ,hw⟩ := gaussian_aggregate_visit_spacing
  refine ⟨κ,hκ,A,hA,δ,hδ,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω] with n hn
  intro K H s e hs he V
  have hK : 1<K := by dsimp only [K]; exact_mod_cast (by omega : 1<n+2)
  have hT : 0<aggregateSeamHorizon K := div_pos (rpow_pos_of_pos (zero_lt_one.trans hK) _)
    (rpow_pos_of_pos (log_pos hK) _)
  apply SpanningDensity.LocalEcho.occupation_of_forbidden_lags V _ _
    (div_nonneg hA.le (zero_lt_one.trans hK).le) (mul_pos hδ hT)
  intro v hv w hw
  exact hn v w s s e e (by linarith only [he]) (by simpa only [two_mul] using hs) hv hw

#print axioms gaussian_aggregate_occupation
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
