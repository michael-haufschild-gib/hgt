import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PauliCoefficients
import GaloisForLFunctions.HTGeometry.MatrixEntriesInSubfield
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.PhaseClock

/-! # Field of the frozen generator, its energies, and its spectral projectors -/

open Matrix Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicTimes
noncomputable section

/-- Entries of the Pauli generator and all its energies are algebraic over the actual couplings. -/
theorem frozen_matrix_entries (k : ℕ) (ω : PathPauliDisorder) :
    let N := k+3
    let u := pathPauliDisorderShell ω (k+1)
    let H : selfAdjoint (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
    let F := IntermediateField.adjoin ℚ (range fun j => (u (pathCoeffEquiv (k+1) j):ℂ))
    let K := algebraicClosure F ℂ
    Complex.I∈K ∧ EntriesIn K H.val ∧ ∀ j, (H.2.isHermitian.eigenvalues j:ℂ)∈K := by
  intro N u H F K
  have hi : Complex.I∈K := mem_algebraicClosure_iff.mpr (GaloisForLFunctions.RHTower.isAlgebraic_I.tower_top F)
  have hx (a) : ((u (pathCoeffEquiv (k+1) a):ℝ):ℂ)∈K := K.algebraMap_mem
    ⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self a)⟩
  have hM : EntriesIn K H.val := by
    intro i j
    let e := qubitConfigFin (k+1+2)
    have h := congrFun (congrFun (reindex_pathHamiltonian u) (e i)) (e j)
    have he : H.val i j=spectralEnsembleMatrix (chainPauliFin N) (fun a => u (pathCoeffEquiv (k+1) a)) (e i) (e j) := by
      simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,e,Equiv.symm_apply_apply] using h
    rw [he]
    exact pauli_entries_mem K hi N _ hx _ _
  refine ⟨hi,hM,fun j => mem_algebraicClosure_iff.mpr ?_⟩
  exact algebraic_matrix_root H.val (fun i l => mem_algebraicClosure_iff.mp (hM i l))
    (hermitianEigenvalue_matrixCharpolyRelation _ H.2.isHermitian j)

#print axioms frozen_matrix_entries
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicTimes
