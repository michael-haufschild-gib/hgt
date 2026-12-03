import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.SpectralCoordinates.Entries.RelativeCharacters

/-! # Rational contact equations force dependence of the relative eigenphases -/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseBoundary.FiniteCertificates.SpectralCoordinates
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℂ]

/-- A nontrivial polynomial equation on the relative evolution gives an
algebraic dependence among the relative unit phases over any field
containing the Hamiltonian entries, its simple energies, and i. -/
theorem contact_dependent {R : Type*} [CommRing R] (κ : R →+* ℝ) {N d : ℕ} (e : Bits N ≃ Fin (d+1)) (H : selfAdjoint (Square (Bits N)))
    (K : IntermediateField F ℂ) (hκ : ∀ r, (κ r:ℂ)∈K) (hI : Complex.I∈K) (hH : EntriesIn K H.val)
    (hE : ∀ k, (H.2.isHermitian.eigenvalues k:ℂ)∈K) (hinj : Function.Injective H.2.isHermitian.eigenvalues)
    (p : EntryPolynomial N R) (v : ℝ) (hz : entryEval κ (relativeOrbit e H v) p=0)
    (hn : ∃ u, entryEval κ (relativeOrbit e H u) p≠0) :
    let E := H.2.isHermitian.eigenvalues
    let b := e.symm 0
    ¬AlgebraicIndependent K (fun i : {j // j≠b} => anchorPhase E i.val v / anchorPhase E b v) := by
  intro E b hfree
  let z (t : ℝ) (i : {j // j≠b}) := anchorPhase E i.val t/anchorPhase E b t
  have h := (eval_zero_iff K z (relative_polynomial_mem κ e H K hκ hI hH hE hinj p) hfree).mp (by exact_mod_cast hz)
  obtain ⟨u,hu⟩ := hn
  exact hu (by exact_mod_cast h u)

#print axioms contact_dependent
end
end GaloisForLFunctions.HTGeometry.PhaseBoundary.FiniteCertificates.SpectralCoordinates

