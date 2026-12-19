import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitRecords.SecondLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitRecords.LocalMemory

/-!
# The gate-count second law on finite records, with local memory

The one-error capstone (gate floors, near-linear ceiling, cap 35D², the 2^{-D} plateau on records
of length W, occupation of polynomial budgets with returns, typical excursions and the waits from
the actual crossing) holds together with the local-memory bound. At every error ε ≤ 1/40 and
budget s ≤ K/8, every record of length 8 · 2^K √N K² contains a date at which no circuit of s
gates fits. So no dip below K/8 gates lasts a Heisenberg time, from any origin.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitRecords
noncomputable section

/-- **The gate-count second law on finite records, with the duration of deep dips.** -/
theorem gaussian_gate_second_law_memory :
    ∃ c C q : ℕ, ∃ τ A₀ δ : ℝ, 0 < τ ∧ 0 < A₀ ∧ 0 < δ ∧
    ∀ γ α : ℝ, 0 ≤ γ → γ < α → α < 1 →
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η : ℝ, 0 < A → 0 < η →
    ∀ s : ℕ → ℕ, SharpOccupation.subcriticalBudget s →
    ∀ l b : ℝ, 0 < l → l < SharpOccupation.physicalArc (1/10) →
      SharpOccupation.physicalArc (1/10) < b →
    ∀ᶠ k : ℕ in atTop,
      (let K := k+3
      let D : ℕ := 2^K
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let σ := SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.prefixCrossing k ω
      let L := ⌊(2:ℝ)^(α*(K:ℝ))⌋₊
      let W := SpectralJets.PrunedSpectrum.window K
      (∀ t : ℝ, 0 ≤ t → HasProjectiveCircuitApproximation K (1/10)
          ⌊(K:ℝ)*(t+1)*Real.exp (25*√(Real.log ((K:ℝ)*(t+1)/(1/10)))+105)⌋₊
          (unitaryEvolution H.val t)) ∧
      (∀ t ∈ Icc A T, ∀ r : ℕ,
        HasProjectiveCircuitApproximation K (1/10) r (unitaryEvolution H.val t) →
          (2-η)*(K:ℝ) < r) ∧
      (∀ t : ℝ, A₀ ≤ (K:ℝ)*|t| → |t| ≤ δ*BlockDilations.AdaptiveCuts.aggregateSeamHorizon K →
        ∀ r : ℕ, HasProjectiveCircuitApproximation K (1/10) r (unitaryEvolution H.val t) →
          τ*(K:ℝ) < r) ∧
      (∀ t : ℝ, HasProjectiveCircuitApproximation K (1/10) (35*D^2) (unitaryEvolution H.val t)) ∧
      (∀ u T' : ℝ, W ≤ T' →
        volume.real (SharpOccupation.visitSet H (D/(32*(K+1))) (1/10) ∩ Icc u (u+T')) ≤
          (1/2:ℝ)^D*T') ∧
      (∀ j ≤ s K, ∀ a T' : ℝ, 2*(2:ℝ)^(D^c) ≤ T' →
        l^D < SharpOccupation.visitFraction H j (1/10) a (a+T') ∧
          SharpOccupation.visitFraction H j (1/10) a (a+T') < b^D) ∧
      (∀ a T' : ℝ, 0 ≤ T' →
        (2:ℝ)^(3*D/16) * volume.real ({u | ¬ ReturnExcursions.IsExcursionWindow H P u
          ((2:ℝ)^(D/4)) ((2:ℝ)^(D^q))} ∩ Icc a (a+T')) ≤ T'+(2:ℝ)^(D^q)) ∧
      σ ≤ (1/2:ℝ)^D*W ∧
      (∀ r : ℕ, PrecisionReturns.firstVisit H σ r (1/10) ≤ (32:ℝ)^D*W) ∧
      L ≤ P ∧ ∀ r ≤ P - L,
        PrecisionReturns.firstVisit H σ r (1/10) - σ ∈ Ioc ((2:ℝ)^(γ*(K:ℝ))) ((2:ℝ)^(D^C))) ∧
      ∀ (r : ℕ) (ε a T' : ℝ), 0 ≤ ε → ε ≤ 1/40 → 8*(r:ℝ) ≤ ((k+1+2:ℕ):ℝ) →
        8*Dephasing.PairedFields.Repulsion.cap (k+1)/(2:ℝ)^(k+1+2) ≤ T' →
        ∃ t ∈ Icc a (a+T'), ¬ HasProjectiveCircuitApproximation (k+1+2) ε r
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) t) := by
  obtain ⟨c, C, q, τ, A₀, δ, hτ, hA₀, hδ, h⟩ := gaussian_gate_second_law
  refine ⟨c, C, q, τ, A₀, δ, hτ, hA₀, hδ, fun γ α hγ hγα hα => ?_⟩
  filter_upwards [h γ α hγ hγα hα, gaussian_memory_linear] with ω hω hm
  intro A T η hA hη s hs l b hl hlx hxb
  filter_upwards [hω A T η hA hη s hs l b hl hlx hxb, (tendsto_add_atTop_nat 1).eventually hm]
    with k hk hmk
  exact ⟨hk, hmk⟩

#print axioms gaussian_gate_second_law_memory

end
end GaloisForLFunctions.HTGeometry.CircuitRecords
