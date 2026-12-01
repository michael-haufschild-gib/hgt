import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs.Laboratory
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.FirstWait

/-! # A two-line spectral test at the original first affordable visit -/

open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
open AngularWindings.PhysicalTubes PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons
noncomputable section

/-- If the original first wait is early, each prescribed energy anchor
has a partner whose single gap carries the full weighted window bound
for the circuit that implements the dip. -/
theorem gaussian_pair_first_wait :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let q := D/2
      let B : ℝ := D.choose q
      let T := (11/10:ℝ)^D
      let H := generator (pathPauliDisorderShell ω (k+1))
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      ∀ s : ℕ, s ≤ P → let v := firstVisit H σ s (1/10)
        T < v-σ ∨ ∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ v ∈ laboratoryDates H C.eval (1/10) ∧
          ∀ j, ∃ i, 2*(B^2*(9/10)^D)+2*B*(2^(D/4)*(3/2)^D) ≤
            pairMass H C.eval q σ (T+witnessTime H) i j := by
  filter_upwards [gaussian_contrast_at_first_wait] with ω hω
  filter_upwards [hω] with k hk
  intro K D q B T H P σ s hs v
  rcases hk s hs with hlate | ⟨C,hC,hfit,L,hL,hzero,hraw⟩
  · exact Or.inl hlate
  refine Or.inr ⟨C,hC,hfit,fun j => ?_⟩
  obtain ⟨i,hi⟩ := pair_dominates_contrast H C.eval L hL q σ (T+witnessTime H) hzero j
  exact ⟨i,hraw.trans hi⟩

#print axioms gaussian_pair_first_wait
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
