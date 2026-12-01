import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Resolved.SubsetPairs

/-! # Macroscopic detuned pairs forced by the first physical dip -/

open Filter Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open AngularWindings.PhysicalTubes PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons CrossingWitnesses
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem mass_per_subset {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : selfAdjoint (Matrix I I ℂ)) (W : unitary (Matrix I I ℂ)) (L : Matrix I I ℂ →L[ℂ] ℂ)
    (hL : ‖L‖≤1) (σ : ℝ) (q : ℕ) (S : ↥((univ : Finset I).powersetCard q)) :
    (∑ i, ‖coefficient H W L σ (q:=q) (S,i)‖)≤1 := by
  let V := H.2.isHermitian.eigenvectorUnitary
  have hm : ‖circuitMinor H W S.val‖≤1 := principal_weight_le (V⁻¹*W*V)⁻¹ S.val
  simp only [coefficient,wave,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,←mul_sum]
  exact mul_le_one₀ hm (sum_nonneg fun _ _ => norm_nonneg _) (weights_norm V L hL)

/-- An early first visit forces a positive net signal using only pairs
whose subsets differ on more than a quarter of all levels, whose detuning
exceeds the resolution cutoff, and whose crossing coefficients have a
definite angular defect. All thresholds hold for the same fitted circuit. -/
theorem gaussian_resolved_first_wait :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let q := D/2
      let B : ℝ := D.choose q
      let η := (9/10:ℝ)^D
      let T := (11/10:ℝ)^D
      let H := generator (pathPauliDisorderShell ω (k+1))
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      ∀ s : ℕ, s ≤ P → let v := firstVisit H σ s (1/10)
        T < v-σ ∨ ∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ v ∈ laboratoryDates H C.eval (1/10) ∧
          ∃ L : Reg K →L[ℂ] ℂ, ‖L‖≤1 ∧ L (unitaryEvolution H.val σ)=0 ∧
            B^2*η ≤ resolvedContrast (univ.powersetCard q) (coefficient H C.eval L σ)
              (frequency H.2.isHermitian.eigenvalues) (T+witnessTime H) η (D/4) := by
  filter_upwards [gaussian_contrast_at_first_wait] with ω hω
  filter_upwards [hω] with k hk
  intro K D q B η T H P σ s hs v
  rcases hk s hs with hlate | ⟨C,hC,hfit,L,hL,hzero,hraw⟩
  · exact Or.inl hlate
  refine Or.inr ⟨C,hC,hfit,L,hL,hzero,?_⟩
  have hcard : Fintype.card (PhaseBoundary.Bits (k+1+2))=D := by
    change Fintype.card (Fin K → Bool)=2^K
    simp
  have hb := resolved_floor (univ.powersetCard q) (coefficient H C.eval L σ)
    (frequency H.2.isHermitian.eigenvalues) (mass_per_subset H C.eval L hL σ q)
    (T+witnessTime H) (pow_nonneg (by norm_num : (0:ℝ)≤9/10) D)
    (pow_le_one₀ (by norm_num : (0:ℝ)≤9/10) (by norm_num)) (D/4)
  simp only [card_powersetCard,card_univ,hcard] at hb
  change 2*(B^2*η)+2*B*(2^(D/4)*(3/2)^D)≤_ at hraw
  change _≤_+B^2*η+2*B*(2^(D/4)*(3/2)^D) at hb
  linarith only [hraw,hb]

#print axioms gaussian_resolved_first_wait
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
