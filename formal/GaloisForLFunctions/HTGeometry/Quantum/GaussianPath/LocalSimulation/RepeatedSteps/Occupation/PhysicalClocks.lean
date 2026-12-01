import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.CompactSimulators
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FrozenChain

/-! # Physical gate cost of tracking a frozen chain by powers of one circuit -/

open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- Almost surely on every prefix, powers of an s-gate circuit can fit at
most the arc fraction from d = 2^K−2−16s free phases. One record threshold
works for every step time in the chosen compact set, every origin, every
step circuit in the budget, and every initial unitary. -/
theorem gaussian_power_occupation :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Reg K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ S : Set ℝ, IsCompact S → 0∉S → ∀ s : ℕ, let d := 2^K-2-s*16
        ∀ e ∈ Ioo (0:ℝ) (Real.sqrt 2), ∀ b : ℝ, ((d:ℝ)+1)*SharpOccupation.physicalArc e^d < b →
          ∀ᶠ M in atTop, ∀ t ∈ S, ∀ C : TwoQubitCircuit K, C.gateCount ≤ s →
            ∀ (a : ℝ) (B : unitary (Reg K)), powerFrequency H a t C.eval B e M < b := by
  filter_upwards [gaussian_all_date_phase_rank] with ω hω k
  intro K H S hS hz s d e he b hb
  apply uniform_power_bound (n:=2^K-2) H S hS _ s he hb
  intro t ht
  obtain ⟨r,g,hi⟩ := hω k t (fun h => hz (h ▸ ht))
  exact ⟨r,g,hi.restrictScalars (R:=ℚ) (algebraMap ℚ _).injective⟩

#print axioms gaussian_power_occupation
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
