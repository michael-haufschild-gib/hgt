import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.BoundaryPoles
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.ScalarWait

/-! # Conditional singular waits lie on finitely many closing-angle progressions -/

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open PrecisionReturns
noncomputable section

/-- A finite family of arithmetic progressions supports all possible atoms
of the first elapsed scalar wait after the original robust crossing. Their
spacings depend only on the terminal-field gap polynomial. -/
theorem gaussian_first_scalar_wait_progressions :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      ∀ S : Set ℝ, volume S=0 → ∀ᵐ y : ℝ ∂(volume : Measure ℝ), let K := k+3
        let H : selfAdjoint (Register K) := ⟨boundaryHamiltonian ω k y,(boundaryHermitian ω k y).isSelfAdjoint⟩
        let P := nearHilbertContinuousCircuitBudget K
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          let d := firstVisit H σ 0 (1/10)-σ
          d∈S → ∃ q : ℤ, ∃ gap∈boundaryPoles ω k, gap≠0 ∧
            d=2*Real.pi*((q:ℝ)+SharpOccupation.physicalArc (1/10))/gap := by
  filter_upwards [gaussian_exceptional_lag_poles,gaussian_conditional_first_scalar_lag] with ω hp hw
  filter_upwards [hw] with k hk
  intro S hS
  filter_upwards [hk S hS] with y hy
  intro K H P
  obtain ⟨σ,hσ,he,hpre,hd⟩ := hy
  refine ⟨σ,hσ,he,hpre,?_⟩
  intro d hmem
  have ht : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! h
    obtain ⟨z,hz,C,hC,herr⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ 0 _).mpr h
    have hcost : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp
      ⟨z,hz,C,hC.trans (Nat.zero_le _),herr⟩
    rw [he] at hcost
    norm_num at hcost
  have hpos := (PhaseBoundary.FiniteCertificates.firstVisit_left_contact H 0 σ
    (by norm_num : (0:ℝ)<1/10) ht).1
  have hn : d≠0 := sub_ne_zero.mpr hpos.ne'
  have hc : d∈scalarSecantLags ω k := by
    by_contra h
    exact hd ⟨hmem,h⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp hc
  obtain ⟨r,hr⟩ := mem_iUnion.mp hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hr
  obtain ⟨j,hj⟩ := mem_iUnion.mp hi
  let κ := 2*Real.pi*((q:ℝ)+SharpOccupation.physicalArc (1/10))
  obtain ⟨hκ,hl⟩ := hp k r i j κ d hj hn
  exact ⟨q,κ/d,hl,div_ne_zero hκ hn,by change d=κ/(κ/d); field_simp⟩

#print axioms gaussian_first_scalar_wait_progressions
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
