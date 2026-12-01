import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.Frontiers
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.PhysicalContacts

/-! # Both absolute dates of the original excursion under one field resampling -/

open Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open PrecisionReturns PhaseBoundary.FiniteCertificates
open private contact_closure from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.OrbitContacts
noncomputable section

private theorem frontier_of_left_contact {f : ℝ→ℝ} (hf : Continuous f) {a v r : ℝ}
    (hav : a<v) (hr : 0<r) (hv : f v=r) (hpre : ∀ t∈Ioo a v, f t≠r) :
    v∈frontier {t | f t=r} := by
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hv,closure_mono (fun _ ht => ht.2) (contact_closure hf hav hr hv hpre)⟩

/-- Conditional on all but the last field, a null set misses both the
first robust crossing and the absolute date of every first affordable
return from it. Both dates are computed anew for each field value. -/
theorem gaussian_conditional_excursion_dates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (S : Set ℝ), volume S=0 →
      ∀ᵐ y : ℝ ∂(volume : Measure ℝ), let K := k+3
        let H : selfAdjoint (Register K) := ⟨boundaryHamiltonian ω k y,(boundaryHermitian ω k y).isSelfAdjoint⟩
        let P := nearHilbertContinuousCircuitBudget K
        ∀ σ>0, orbitCircuitDistance H P σ=9/80 → (∀ u∈Ico 0 σ, orbitCircuitDistance H P u<9/80) →
          σ∉S ∧ ∀ s≤P, firstVisit H σ s (1/10)∉S := by
  filter_upwards [gaussian_conditional_transition_dates] with ω hw k S hS
  filter_upwards [hw k (9/80) (by norm_num) S hS,hw k (1/10) (by norm_num) S hS] with y hσ hv
  intro K H P σ hpos he hpre
  refine ⟨fun ht => hσ P σ ht hpos.ne' (frontier_of_left_contact (orbitCircuitDistance_lipschitz H P).continuous
    hpos (by norm_num) he (fun u hu => (hpre u ⟨hu.1.le,hu.2⟩).ne)),?_⟩
  intro s hs
  have hout : 1/10<orbitCircuitDistance H s σ := by
    by_contra! h
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ s _).mpr h
    have hh : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp
      ⟨z,hz,C,hC.trans hs,hfit⟩
    rw [he] at hh
    norm_num at hh
  obtain ⟨hafter,hcontact,hprior⟩ := firstVisit_left_contact H s σ (by norm_num : (0:ℝ)<1/10) hout
  intro hdate
  exact hv s _ hdate (hpos.trans hafter).ne' (frontier_of_left_contact (orbitCircuitDistance_lipschitz H s).continuous
    hafter (by norm_num) hcontact (fun u hu => (hprior u hu).ne'))

#print axioms gaussian_conditional_excursion_dates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
