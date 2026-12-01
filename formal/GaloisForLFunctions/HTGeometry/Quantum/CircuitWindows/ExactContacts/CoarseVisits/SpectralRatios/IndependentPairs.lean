import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactContacts.CoarseVisits.SpectralRatios.GateField

/-! # Independent ratios between arbitrary pairs of circuit eigenvalues -/

open Matrix Set
namespace GaloisForLFunctions.HTGeometry.ExactContacts.CoarseVisits
noncomputable section

/-- A circuit with j physical gates carries at most 16j algebraically
independent ratios of eigenvalues. Each ratio may use its own numerator and denominator. -/
theorem spectral_pair_gate_bound {N : ℕ} (C : TwoQubitCircuit N)
    {I : Type} [Fintype I] (a : I → ℂ) (ha : ∀ i, a i ∈ spectrum ℂ C.eval.val)
    (f : I → ℂ) (hf : ∀ i, f i ∈ spectrum ℂ C.eval.val)
    (h : AlgebraicIndependent ℚ (fun i => f i/a i)) : Fintype.card I ≤ C.gateCount*16 := by
  obtain ⟨F,hF,hroot⟩ := circuit_spectral_field C
  let y (i : I) : F := ⟨f i/a i,F.div_mem (hroot (hf i)) (hroot (ha i))⟩
  have hy : AlgebraicIndependent ℚ y := AlgebraicIndependent.of_comp F.val h
  have hh := hy.cardinalMk_le_trdeg.trans hF
  simpa only [Cardinal.mk_fintype,Nat.cast_le] using hh

#print axioms spectral_pair_gate_bound
end
end GaloisForLFunctions.HTGeometry.ExactContacts.CoarseVisits
