import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.FrozenChain

/-! # Survival of every computational subspace at every nonzero date -/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
open FirstGate.Boundary
noncomputable section

/-- For every set of d distinct computational configurations the
propagator compressed to that set has nullity at most one, at every
nonzero date of the same frozen draw. -/
theorem gaussian_all_date_principal_blocks :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, ∀ t : ℝ, t≠0 →
      ∀ (d : ℕ) (a : Fin d ↪ (Fin (k+3) → Bool)), d ≤
        ((unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) t).submatrix a a).rank+1 := by
  filter_upwards [gaussian_all_date_block_rank] with ω hh k t ht d a
  apply hh k t ht d a a (fun _ => 1) (fun _ => one_ne_zero)
  have hone (V : unitary (Matrix (Fin (k+3)→Bool) (Fin (k+3)→Bool) ℂ)) :
      spectralFunction V (fun _ => 1)=1 := by
    rw [spectralFunction,Matrix.diagonal_one,map_one]
  rw [hone,Matrix.submatrix_one a a.injective,Matrix.det_one]
  exact one_ne_zero

#print axioms gaussian_all_date_principal_blocks
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
