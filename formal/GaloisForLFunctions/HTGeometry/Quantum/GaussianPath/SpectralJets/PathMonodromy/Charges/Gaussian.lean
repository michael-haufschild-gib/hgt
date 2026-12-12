import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Detector
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Transport.Escape
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.GaussianRank

/-! # Simultaneous full response on prescribed charge subspaces -/

open Matrix MvPolynomial MeasureTheory
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets SpectralJets.IsospectralFrames
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def pathResponse (K : ℕ) (x : Coeff K → ℝ) (w : I → List (Coeff K)) :=
  response (chainPauliFin_isHermitian K) x w

theorem sorted_packet (x : Coeff K → ℝ)
    (hx : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K)) :
    packet (chain K) (realEmbed x) (sortedLabels (chainPauliFin_isHermitian K) x) := by
  let h := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x
  refine ⟨Complex.ofReal_injective.comp (injective_sortedEnsembleSpectrum _ hx),?_⟩
  intro i
  have he : atPoint (chain K) (realEmbed x) = spectralEnsembleMatrix (chainPauliFin K) x :=
    chain_atPoint _ _
  rw [he,h.charpoly_eq,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (Tuple.sort h.eigenvalues i))
  simp [sortedLabels,sortedEnsembleSpectrum,sortedTuple]

theorem symmetric_chain (k : ℕ) : symmetric (chain (k+3)) := by
  obtain ⟨p,v,hi,hr,hl⟩ := chain_monodromy k
  exact ⟨p,v,⟨hi,hr⟩,hl⟩

/-- A family of mixed derivatives independent modulo constants at one
simple chain has a nonsingular pairing against every prescribed projective
charge basis of the same size, almost surely and for every labeling. -/
theorem gaussian_pairing (k : ℕ) (w : I → List (Coeff (k+3)))
    (c : I → Fin (2^(k+3)) → ℝ) (hc : independentModConstants c)
    (x : Coeff (k+3) → ℝ) (hx : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)))
    (hr : independentModConstants (pathResponse (k+3) x w)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ τ : Equiv.Perm (Fin (2^(k+3))),
      (pairing (pathResponse (k+3) (sample k ω) w) c τ).det ≠ 0 := by
  obtain ⟨σ,hσ⟩ := exists_nonsingular_pairing hr hc
  have h := gaussian_transfer (symmetric_chain k) ((sorted_packet x hx).relabel σ)
    (chargeMinor (chainPauliFin (k+3)) w c) ((eval_chargeMinor _ hx σ w c).mpr hσ)
  filter_upwards [(gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae h,
    simple_prefix] with ω hω hs τ
  exact (eval_chargeMinor _ (hs k) τ w c).mp (hω _ ((sorted_packet _ (hs k)).relabel τ))

/-- One event for all finite families of rational charges and every
selection of response orders with a simple physical rank witness. -/
theorem gaussian_all_pairings :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k r : ℕ) (w : Fin r → List (Coeff (k+3)))
      (c : Fin r → Fin (2^(k+3)) → ℚ),
      independentModConstants (fun i j => (c i j : ℝ)) →
      (∃ x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)),
        independentModConstants (pathResponse (k+3) x w)) →
      ∀ τ : Equiv.Perm (Fin (2^(k+3))),
        (pairing (pathResponse (k+3) (sample k ω) w) (fun i j => (c i j : ℝ)) τ).det ≠ 0 := by
  apply ae_all_iff.mpr
  intro k
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro w
  apply ae_all_iff.mpr
  intro c
  by_cases h : independentModConstants (fun i j => (c i j : ℝ)) ∧
      ∃ x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)),
        independentModConstants (pathResponse (k+3) x w)
  · obtain ⟨hc,x,hx,hr⟩ := h
    filter_upwards [gaussian_pairing k w _ hc x hx hr] with _ hω
    exact fun _ _ => hω
  exact .of_forall fun _ hc hw => (h ⟨hc,hw⟩).elim

#print axioms gaussian_all_pairings
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
