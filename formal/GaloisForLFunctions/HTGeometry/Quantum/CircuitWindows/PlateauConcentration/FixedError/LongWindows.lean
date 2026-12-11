import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.MedianWindows
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.WindowPasting

/-! # Long hard windows below the maximum-priced median -/

open Set MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open SharpOccupation PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
noncomputable section

/-- A discount of (1+u) concentration widths from a maximum-certified tier
supports intervals of length proportional to exp(u²). Their exceptional
center fraction is at most exp(−u²), for every moving observation origin. -/
theorem gaussian_maximum_long_windows :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let d : ℕ := 2^K-1
      let L := 35*2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let B (g : ℝ) := unresolvedCount H.2.isHermitian.eigenvalues g * L +
        windowGateBound K (resolvingWindow g)
      let R := 2*(1/100000)/(1+circuitHamiltonianSpectralWidth H)
      ∃ m > P, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ j : ℕ, (j ≤ P ∨ ∃ g > (0:ℝ), localizedBudget K (B g+4*j+B g) < m) →
          ∀ s : ℕ, ∀ u ≥ (0:ℝ), (s:ℝ)+(1+u)*Real.sqrt d*(L:ℝ) ≤ j →
            hardWindowFractionLower H s ((⌊Real.exp (u^2)⌋₊:ℝ)*R) (1-Real.exp (-u^2)) := by
  filter_upwards [gaussian_maximum_median_windows] with ω hw
  filter_upwards [hw] with k hk
  intro K d L H P B R
  obtain ⟨m,hP,hm,ht⟩ := hk
  exact ⟨m,hP,hm,fun j hj s u hu hgap =>
    hardWindowFractionLower_exp H ((ht j hj).2 s u hu hgap)⟩

#print axioms gaussian_maximum_long_windows
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
