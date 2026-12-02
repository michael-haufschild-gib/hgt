import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.PhysicalMinors
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates

/-! # First-order longitudinal response survives removal of spectral levels -/

open Matrix MeasureTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
open SpectralJets SpectralJets.Doublets
noncomputable section

/-- On one Gaussian chain, delete any g levels and allow an arbitrary
scalar offset and an arbitrary multiple of the energy. The remaining
onsite occupation columns are independent whenever the unmeasured
spins have more than g+1 configurations. -/
theorem gaussian_longitudinal_after_deletions :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (n : ℕ) (S : Finset (Fin (n+2))) (g : ℕ),
      g+1<Fintype.card ({i : Fin (n+2) // i∉S}→Bool) →
      let θ := fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)
      let H := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian (n+2)) θ
      let U := H.eigenvectorUnitary.val
      let E (s : Fin (2^(n+2))) := (H.eigenvalues s:ℂ)
      ∀ T : Finset (Fin (2^(n+2))), T.card≤g → ∀ (b d : ℂ) (u : S→ℂ),
        (∀ s∉T, b+d*E s+(∑ i : S, (Uᴴ*siteOccupation ℂ (n+2) i*U) s s*u i)=0) →
          ∀ i, u i=0 := by
  classical
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro S
  apply ae_all_iff.mpr
  intro g
  by_cases hg : g+1<Fintype.card ({i : Fin (n+2) // i∉S}→Bool)
  · have h := (gaussian_pauli_prefix_coordinates_law n).quasiMeasurePreserving.ae (typical_moment_minor n S g hg)
    filter_upwards [h] with ω hω
    intro _ θ H U E T hT b d u hzero
    let A (i : S) := siteOccupation ℂ (n+2) i
    let Q (s : Fin (2^(n+2))) (i : S) := (Uᴴ*A i*U) s s
    have he := moments_eq_power (g:=g) (spectralEnsembleMatrix (chainPauliFin (n+2)) θ) A
      H.eigenvectorUnitary E (isHermitian_eq_conj_diagonal H)
    have hr : LinearIndependent ℂ (responseRows g E Q*vandermonde E) := by
      rw [←he]
      rw [←numberedBackground_eq n θ]
      exact hω
    have hi : LinearIndependent ℂ (responseRows g E Q) := LinearIndependent.of_comp (vandermonde E).vecMulLinear hr
    exact no_sparse_response g E Q hi T hT b d u hzero
  · exact .of_forall fun _ h => (hg h).elim

#print axioms gaussian_longitudinal_after_deletions
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
