import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactContacts.CoarseVisits.SpectralRatios.IndependentPairs

/-! # Transcendence rank of a circuit spectrum in an arbitrary basis -/

open Matrix Set
namespace GaloisForLFunctions.HTGeometry.ExactContacts.CoarseVisits
noncomputable section

/-- A circuit with j physical gates carries at most 16j algebraically
independent ratios of eigenvalues. Passing to any basis and multiplying
every eigenvalue by the same phase both preserve the ratios. -/
theorem spectral_ratio_gate_bound {N : ℕ} (C : TwoQubitCircuit N)
    {I : Type} [Fintype I] (a : ℂ) (ha : a ∈ spectrum ℂ C.eval.val)
    (f : I → ℂ) (hf : ∀ i, f i ∈ spectrum ℂ C.eval.val)
    (h : AlgebraicIndependent ℚ (fun i => f i/a)) : Fintype.card I ≤ C.gateCount*16 := by
  exact spectral_pair_gate_bound C (fun _ => a) (fun _ => ha) f hf h

#print axioms spectral_ratio_gate_bound
end
end GaloisForLFunctions.HTGeometry.ExactContacts.CoarseVisits
