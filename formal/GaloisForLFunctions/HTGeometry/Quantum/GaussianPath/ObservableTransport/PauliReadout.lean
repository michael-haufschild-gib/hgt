import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.GaussianRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.PauliDeterminant

/-! # Exact all-date gate cost for a single Pauli readout -/
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport
open SpectralJets.SelectedDates SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open private localPauli_mem_gaussianInt from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.Discriminant
noncomputable section

private theorem word_entries {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (F : IntermediateField K ℂ) (hI : Complex.I∈F) (P : Fin n→Option (Fin 3)) :
    EntriesIn F (finitePauliMatrix P) := by
  intro a b
  apply F.prod_mem
  intro i _
  obtain ⟨v,hv⟩ := localPauli_mem_gaussianInt (P i) (a i) (b i)
  rw [←hv]
  change (v:ℂ)∈F
  rw [GaussianInt.toComplex_def]
  exact F.add_mem (F.intCast_mem _) (F.mul_mem (F.intCast_mem _) hI)

/-- At every nonzero date an exact readout of any nonidentity Pauli,
including a prescribed single spin, needs at least (2^N−2)/32 gates. -/
theorem gaussian_pauli_transport_gate_floor : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
    let N := k+3
    let H := pathHamiltonian (pathPauliDisorderShell ω (k+1))
    ∀ P : Fin N→Option (Fin 3), P ≠ (fun _ => none) → ∀ t : ℝ, t≠0 → ∀ C : TwoQubitCircuit N,
      let A := finitePauliMatrix P
      unitaryEvolution H t*A=(C.eval.val*A*(C.eval⁻¹).val)*unitaryEvolution H t →
        2^N≤32*C.gateCount+2 := by
  filter_upwards [gaussian_transport_rank,gaussian_pauli_commutators] with ω hr hd k
  intro N H P hP t ht C A hfit
  let u := pathPauliDisorderShell ω (k+1)
  let K := algebraicClosure (sampledField ℚ (fun i => u (pathCoeffEquiv (k+1) i))) ℂ
  let f : Fin 0→ℂ := Fin.elim0
  let F := IntermediateField.adjoin K (range f)
  have hI : Complex.I∈K := (AlgebraicTimes.frozen_matrix_entries k ω).1
  have hA : EntriesIn F A := word_entries F (F.algebraMap_mem (⟨Complex.I,hI⟩:K)) P
  have h := hr k 0 f A hA t ht C hfit
  have he := hd (k+1) P hP
  change (H*A-A*H).rank=2^N at he
  change (H*A-A*H).rank≤2*(0+C.gateCount*16+1) at h
  omega

#print axioms gaussian_pauli_transport_gate_floor
end
end GaloisForLFunctions.HTGeometry.ObservableTransport
