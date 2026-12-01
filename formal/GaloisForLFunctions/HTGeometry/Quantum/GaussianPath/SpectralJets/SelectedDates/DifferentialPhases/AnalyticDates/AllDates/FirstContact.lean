import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FrozenChain
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PauliFields.FrozenEntries
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.SpectralCoordinates.OrbitFunctions
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.PhysicalContacts

/-! # Exactly one lost relative-phase degree at the original circuit contacts -/

open Set Filter MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open AlgebraicTimes PrecisionReturns PhaseBoundary PhaseBoundary.FiniteCertificates PhaseBoundary.FiniteCertificates.SpectralCoordinates
noncomputable section

/-- At the first near-Hilbert crossing and its ensuing first returns
through the crossing budget, exactly one of the D−1 relative-phase
degrees is lost over the sampled coupling field. -/
theorem gaussian_first_contact_phase_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let x := fun j => u (pathCoeffEquiv (k+1) j)
      let H : selfAdjoint (Square (Bits N)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget N
      let E := H.2.isHermitian.eigenvalues
      let rankAt (t : ℝ) := ∃ b : Bits N, let z (j : Bits N) := anchorPhase E j t/anchorPhase E b t
        (∃ f : Fin (2^N-2) → Bits N, AlgebraicIndependent (sampledField ℚ x) (z ∘ f)) ∧
          ¬AlgebraicIndependent (sampledField ℚ x) (fun j : {i // i≠b} => z j.val)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        rankAt σ ∧ ∀ s≤P, rankAt (firstVisit H σ s (1/10)) := by
  filter_upwards [gaussian_first_contact_equations,gaussian_all_date_phase_rank,
    gaussian_path_all_prefixes_maximally_projective] with ω hw hh hm
  filter_upwards [hw] with k hk
  intro N u x H P E rankAt
  obtain ⟨σ,hσ,hc,hpre,hcert⟩ := hk
  let d := 2^N-1
  let e₀ : Bits N ≃ Fin (d+1) := (Fintype.equivFin _).trans (finCongr (by
    have hn := Nat.two_pow_pos N
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; dsimp only [d]; omega))
  let K := algebraicClosure (sampledField ℚ x) ℂ
  have hκ (r : ℚ) : ((Rat.castHom ℝ r:ℝ):ℂ)∈K := by simpa using SubfieldClass.ratCast_mem K r
  obtain ⟨hI,hM,hE⟩ := frozen_matrix_entries k ω
  have rank (v : ℝ) (hv : 0<v)
      (h : ∀ e : Bits N ≃ Fin (d+1), ∃ p : EntryPolynomial N ℚ,
        entryEval (Rat.castHom ℝ) (relativeOrbit e H v) p=0 ∧ ∃ t, entryEval (Rat.castHom ℝ) (relativeOrbit e H t) p≠0) :
      rankAt v := by
    obtain ⟨b,f,hi⟩ := hh k v hv.ne'
    let e := (Equiv.swap b (e₀.symm 0)).trans e₀
    have he : e.symm 0=b := by simp [e]
    obtain ⟨p,hp,hn⟩ := h e
    refine ⟨b,⟨f,hi⟩,fun hind => ?_⟩
    have hdep := contact_dependent _ e H K hκ hI hM hE (hm k).injective p v hp hn
    dsimp only at hdep
    rw [he] at hdep
    exact hdep hind.algebraicClosure
  exact ⟨σ,hσ,hc,hpre,rank σ hσ (fun e => (hcert e).1),fun s hs => rank _
    (hσ.trans_le (firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10)).1.1) (fun e => (hcert e).2 s hs)⟩

#print axioms gaussian_first_contact_phase_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
