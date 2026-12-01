import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.StrictDistances
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.FirstContact

/-! # Strict separation of polynomial-budget first returns at fixed error -/

open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
open PrecisionReturns ReturnExcursions.LocalTangents.Multiplicity PhaseBoundary.FiniteCertificates.BudgetComparisons
noncomputable section

/-- From the first near-Hilbert crossing, a polynomial increase in the gate
budget strictly advances the first affordable date, simultaneously for every
low budget. Both visits use the same frozen Hamiltonian and error 1/10. -/
theorem gaussian_polynomial_budget_strict_return :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := generator (pathPauliDisorderShell ω (k+1))
      let P := nearHilbertContinuousCircuitBudget K
      let σ := ReturnExcursions.Iterated.crossing H P 0
      ∀ s ≤ P, firstVisit H σ (correctionBudget K s) (1/10) <
        firstVisit H σ s (1/10) := by
  filter_upwards [gaussian_all_date_circuit_multiplicity,gaussian_first_return_active_rank] with ω hm hf
  filter_upwards [hf] with k hk
  intro K H P σ s hs
  let v := firstVisit H σ s (1/10)
  let U := unitaryEvolution H.val v
  obtain ⟨⟨C,z,hC,hz,hfit⟩,hall⟩ := hk s hs
  let r := activeRank (U-z • C.eval.val)
  let b := C.gateCount+r^2*(2*K+1)
  have he : (0:ℝ)<1/10 := by norm_num
  have hb : firstVisit H σ b (1/10)<v := (hall C z hC hz hfit).2
  obtain ⟨hσ,w,hw,B,hB,hd⟩ := (firstVisit_isLeast H σ b he).1
  have hσ0 : 0≤σ := Real.sInf_nonneg (fun _ ht => ht.1)
  have hv : v≠0 := ne_of_gt ((hσ0.trans hσ).trans_lt hb)
  have hr : r≤2*(C.gateCount*16+3) := (hm k v hv C).2 z hz
  have hcost : b ≤ s+(32*s+6)^2*(2*K+1) := by
    exact Nat.add_le_add hC (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : r≤32*s+6) 2))
  exact lt_of_le_of_lt ((firstVisit_isLeast H σ _ he).2
    ⟨hσ,w,hw,B,hB.trans hcost,hd⟩) hb

#print axioms gaussian_polynomial_budget_strict_return
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
