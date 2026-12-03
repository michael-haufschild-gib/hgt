import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates.PhysicalBands
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.ScalarOptimality

/-! # Sharp two-date rank thresholds at inverse-root physical lags -/

open Matrix Real MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
noncomputable section
private abbrev prefixHamiltonian (ω : PathPauliDisorder) (n : ℕ) : selfAdjoint (Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) ℂ) :=
  ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩

/-- The optimal total discarded fraction is one minus the largest mass of
an arc of half-width 4a under the wrapped Gaussian. A scalar update suffices
above the threshold, for every division of the rank between the two dates. -/
theorem gaussian_critical_two_dates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (t : ℕ→ℝ) (x : NNReal), x≠0 →
      Tendsto (fun n => (n+2:ℕ)*(t n)^2) atTop (𝓝 (x:ℝ)) →
      ∀ a∈Ioo (0:ℝ) (π/4), let θ := 1-(peak x (4*a)).toReal
        (∀ (C : (n : ℕ)→TwoQubitCircuit (n+2)), Tendsto (fun n => ((C n).gateCount:ℝ)/(n+2:ℕ))
            atTop (𝓝 0) → ∀ (z : ℕ→ℂ) (hz : ∀ n, ‖z n‖=1) (β : ℝ), β<θ →
          ∀ᶠ n : ℕ in atTop, ∀ (v : ℝ) (r s : ℕ), twoDateFit (prefixHamiltonian ω n) v (t n)
            (update (C n) (z n) (hz n)) r s (2*sin a) → β*(2:ℝ)^(n+2)<((r+s:ℕ):ℝ)) ∧
        (∀ β>θ, ∃ z : ℕ→ℂ, ∃ hz : ∀ n, ‖z n‖=1, ∀ᶠ n : ℕ in atTop,
          ∀ (v : ℝ) (r s : ℕ), β*(2:ℝ)^(n+2)≤((r+s:ℕ):ℝ) →
            twoDateFit (prefixHamiltonian ω n) v (t n) (update (TwoQubitCircuit.one _) (z n) (hz n)) r s (2*sin a)) := by
  filter_upwards [gaussian_critical_rank_floor,gaussian_empty_critical_rank] with ω hlo hhi
  intro t x hx ht a ha θ
  have hangle : 4*a∈Ioo (0:ℝ) π := ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have hab : 2*a≤π/2 := by linarith only [ha.2]
  have he : 4*a/2=2*a := by ring
  constructor
  · intro C hC z hz β hβ
    filter_upwards [hlo C t x hx ht hC z hz _ hangle β hβ] with n hn
    intro v r s hf
    rw [he] at hn
    have hr := (physical_pair_iff _ _ _ _ _ _ ha.1.le hab).mp hf
    exact ((lt_div_iff₀ (by positivity : 0<(2:ℝ)^(n+2))).mp hn).trans_le (Nat.cast_le.mpr hr)
  · intro β hβ
    obtain ⟨z,hz,hh⟩ := hhi t x hx ht _ hangle β hβ
    refine ⟨z,hz,?_⟩
    filter_upwards [hh] with n hn
    intro v r s hr
    rw [he] at hn
    apply (physical_pair_iff _ _ _ _ _ _ ha.1.le hab).mpr
    exact Nat.cast_le.mp (((div_lt_iff₀ (by positivity : 0<(2:ℝ)^(n+2))).mp hn).le.trans hr)

#print axioms gaussian_critical_two_dates
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
