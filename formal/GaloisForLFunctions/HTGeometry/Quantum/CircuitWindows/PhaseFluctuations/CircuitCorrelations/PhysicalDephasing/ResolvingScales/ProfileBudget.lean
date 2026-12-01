import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.GapProfile
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.RetunedCircuit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.QuantileClock

/-! # Synthesis at every spectral resolving scale -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

/-- Cost for a given scale. Simulating the true Hamiltonian and correcting
the unresolved levels are charged separately in each of the two conjugating circuits. -/
def profileBudget {K d : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1))
    (H : selfAdjoint (Reg K)) (g : ℝ) : ℕ :=
  let s := phaseQuantile hK e (hermitianEigenbasisUnitary H.2.isHermitian)
  let r := unresolvedCount H.2.isHermitian.eigenvalues g
  let b := r*(35*2^K)+driftCost hK H (resolvingWindow g)
  roundedBudget K (b+(s+s)+b)

/-- At every scale the phase-quantile bound pays for exactly the
minimum number of energies that must move to resolve the spectrum. -/
theorem every_phase_profile {K d : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1))
    (H : selfAdjoint (Reg K)) (g : ℝ) (hg : 0<g) (z : Fin d → UnitAddCircle) :
    HasProjectiveCircuitApproximation K (1/10) (profileBudget hK e H g)
      (projectiveSpectralMatrix e (hermitianEigenbasisUnitary H.2.isHermitian) z) := by
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let E := H.2.isHermitian.eigenvalues
  obtain ⟨S,F,hS,ha,hsep⟩ := retuned_levels E hg
  let J := fromLevels V F
  let b := driftCost hK H (resolvingWindow g)
  have hsim (t : ℝ) (ht : |t|≤resolvingWindow g) :
      HasProjectiveCircuitApproximation K (1/100000) (S.card*(35*2^K)+b) (unitaryEvolution J.val t) :=
    retuned_date hK H S F ha t _ (driftCost_spec hK H _ t ht)
  have h := quantile_clock hK e V J F rfl hg hsep hsim z
  rw [hS] at h
  exact h

#print axioms every_phase_profile
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
