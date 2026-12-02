import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.Discriminant
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates
import GaloisForLFunctions.HTGeometry.ChainPauliFinEscape

/-! # Simple-spectrum witnesses for linear observations of a physical Gaussian prefix -/

open Matrix MeasureTheory Filter Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

theorem shell_of_chain_span {n : ℕ} {A : Reg (n+2)} (hA : A∈pauliChainSpan (n+2)) :
    ∃ u : PathShell n, pathHamiltonian u=A := by
  obtain ⟨θ,hθ⟩ := mem_range_spectralEnsembleMatrix_of_mem_span (reindexFin_mem_span_range_chainPauliFin hA)
  let u : PathShell n := WithLp.toLp 2 (fun l => θ ((pathCoeffEquiv n).symm l))
  refine ⟨u,(Matrix.reindex (qubitConfigFin (n+2)) (qubitConfigFin (n+2))).injective ?_⟩
  rw [reindex_pathHamiltonian]
  change spectralEnsembleMatrix _ (fun j => θ ((pathCoeffEquiv n).symm (pathCoeffEquiv n j)))=_
  simpa only [Equiv.symm_apply_apply] using hθ

/-- A complex-linear observation of the original physical matrix which
preserves Hermitian matrices has generically simple spectrum as soon as
one member of this same chain span has simple observed spectrum. -/
theorem gaussian_observed_simple {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : Reg (n+2) →ₗ[ℂ] Matrix I I ℂ) (hL : ∀ A : Reg (n+2), A.IsHermitian → (L A).IsHermitian)
    (hw : ∃ A∈pauliChainSpan (n+2), (L A).charpoly.Separable) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, (L (pathHamiltonian (pathPauliDisorderShell ω n))).charpoly.Separable := by
  classical
  let Q (i) := finitePauliMatrix (pathWord (pathCoeffEquiv n i))
  have hsum (u : PathShell n) : L (pathHamiltonian u)=∑ j, (u (pathCoeffEquiv n j):ℂ) • L (Q j) := by
    rw [pathHamiltonian_eq_sum,map_sum]
    simp_rw [map_smul]
    exact ((pathCoeffEquiv n).sum_comp (fun j => (u j:ℂ) • L (finitePauliMatrix (pathWord j)))).symm
  obtain ⟨A,hA,hw⟩ := hw
  obtain ⟨u,rfl⟩ := shell_of_chain_span hA
  have hh := gaussian_simple_pencil (fun i => L (Q i)) (fun i => hL _ (finitePauliMatrix_isHermitian _))
    ⟨fun i => u (pathCoeffEquiv n i),(hsum u) ▸ hw⟩
  filter_upwards [(gaussian_pauli_prefix_coordinates_law n).quasiMeasurePreserving.ae hh] with ω h
  rwa [hsum]

#print axioms gaussian_observed_simple
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
