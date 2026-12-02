import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.FieldResampling
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.FirstScalarWait

/-! # Conditional absolute continuity of the original first elapsed scalar wait -/

open Set MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open PrecisionReturns
noncomputable section

/-- Revealing every coupling except the last longitudinal field leaves
an absolutely continuous elapsed time from the actual first near-Hilbert
crossing to the actual first scalar return. The crossing is recomputed
at each field setting. -/
theorem gaussian_conditional_scalar_wait_ac :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ∀ S : Set ℝ, volume S=0 →
      ∀ᵐ y : ℝ ∂(volume : Measure ℝ), let j := k+1
        let P := nearHilbertContinuousCircuitBudget (j+3)
        let H := (⟨boundaryHamiltonian ω j y,(boundaryHermitian ω j y).isSelfAdjoint⟩ :
          selfAdjoint (PrecisionReturns.Register (j+3)))
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          firstVisit H σ 0 (1/10)-σ∉S := by
  let κ (q : ℤ) := 2*Real.pi*((q:ℝ)+SharpOccupation.physicalArc (1/10))
  have hh := ae_all_iff.mpr fun k => ae_all_iff.mpr fun q : ℤ => conditional_gap_exclusion k (κ q)
  filter_upwards [gaussian_first_scalar_wait_progressions,hh] with ω hp hω
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hp] with k hk
  intro S hS
  filter_upwards [hk S hS,ae_all_iff.mpr (hω k)] with y hy hy'
  intro j P H
  obtain ⟨σ,hσ,he,hpre,hpos⟩ := hy
  refine ⟨σ,hσ,he,hpre,?_⟩
  intro hmem
  obtain ⟨q,g,hg,hne,hd⟩ := hpos hmem
  have hout : 1/10 < orbitCircuitDistance H 0 σ := by
    by_contra! h
    obtain ⟨a,ha,Q,hQ,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ 0 _).mpr h
    have he' : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp
      ⟨a,ha,Q,hQ.trans (Nat.zero_le _),hfit⟩
    linarith only [he,he']
  have hwait := (PhaseBoundary.FiniteCertificates.firstVisit_left_contact H 0 σ
    (by norm_num : (0:ℝ)<1/10) hout).1
  exact hy' q σ hσ he hpre g hg hne (sub_ne_zero.mpr hwait.ne') hd

#print axioms gaussian_conditional_scalar_wait_ac
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
