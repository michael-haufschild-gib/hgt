import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Contacts.Packet
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.SelectedGap
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.PhaseClock

/-! # The date and free phase coordinates of the first scalar return -/

open Set Filter MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets SpectralJets.IsospectralFrames SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
open ReturnExcursions.OriginalWait.PrecisionResponse PrecisionReturns SharpOccupation EmptyVisitFlux

private theorem selected_pivot {k : ℕ} {ω : PathPauliDisorder} {t : ℝ} (ht : 0 < t)
    (i j : Level k) {g q : ℝ} (hg : 0 < g) (h : g = pivot k i j ω / (2*π))
    (he : t*g = q) : i ≠ j ∧ 0 < q ∧ t * pivot k i j ω = 2*π*q := by
  have hp : 0 < q := he ▸ mul_pos ht hg
  refine ⟨?_,hp,?_⟩
  · rintro rfl
    simp [pivot] at h
    exact hg.ne' h
  rw [h,←mul_div_assoc] at he
  exact (div_eq_iff two_pi_pos.ne').mp he |>.trans (mul_comm _ _)

/-- For any prescribed sequence of null tests the absolute date of the
first scalar return and all choices of at most 2K−2 off-pair phases
avoid the corresponding tests, on all large prefixes of one draw.
Each lift is arbitrary, including a lift chosen by the visit. -/
theorem original_return_lifts (N : (k r : ℕ) → Set (ℝ × (Fin r → ℝ)))
    (hN : ∀ k r, volume (N k r) = 0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ = 9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t < 9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        ∃ i j : Level k, ∃ n : ℤ, i ≠ j ∧ 0 < n ∧
          v * pivot k i j ω = 2*π*((n:ℝ)-physicalArc (1/10)) ∧
          ∀ r ≤ 2*K-2, ∀ (e : Fin r ↪ Outside i j) (z : Fin r → ℝ),
            (∀ a, angle k ω v (e a).val j = ↑(z a)) → (v,z) ∉ N k r := by
  let Q := fun n : ℤ => (n:ℝ) - physicalArc (1/10)
  have ht := ae_all_iff.mpr fun k => ae_all_iff.mpr fun r =>
    gaussian_contact_avoidance Q (hN k r)
  filter_upwards [gaussian_original_scalar_precision_readings,ht,
    gaussian_path_all_prefixes_maximally_projective] with ω hω htests hspec
  filter_upwards [hω] with k hk
  intro K H P
  obtain ⟨σ,hσ,hl,hpre,i,j,n,hij,hn,he,_⟩ := hk
  let v := firstVisit H σ 0 (1/10)
  have hv : 0 < v := hσ.trans_le (firstVisit_isLeast H σ 0
    (by norm_num : (0:ℝ)<1/10)).1.1
  obtain ⟨p,hp⟩ := physical_sorted_order k ω (hspec k).injective
  let w (l) := -H.2.isHermitian.eigenvalues l/(2*π)
  have hw : w i - w j = pivot k (p j) (p i) ω / (2*π) := by
    change -H.2.isHermitian.eigenvalues i/(2*π) - -H.2.isHermitian.eigenvalues j/(2*π) = _
    rw [←sub_div,neg_sub_neg]
    exact congrArg (· / (2*π)) (congrArg₂ (· - ·) (hp j) (hp i))
  have heq : v * (w i - w j) = Q n := eq_sub_of_add_eq he
  obtain ⟨hne,hq,hdate⟩ := selected_pivot hv _ _ (sub_pos.mpr hij) hw heq
  refine ⟨σ,hσ,hl,hpre,p j,p i,n,hne,hn,hdate,?_⟩
  intro r hr e
  exact htests k r k hr _ _ hne e n hq.ne' v hv.ne' hdate

#print axioms original_return_lifts
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
