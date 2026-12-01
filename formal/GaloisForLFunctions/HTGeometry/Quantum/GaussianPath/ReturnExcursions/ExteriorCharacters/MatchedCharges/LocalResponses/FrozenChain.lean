import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.FirstReturn
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Grid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Resolution
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Observables

/-! # All physical coupling responses at the original first return -/

open Finset Matrix Filter
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
open AngularWindings.PhysicalTubes PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons
open FirstGate.ResponseWeights
noncomputable section

/-- One partition of the half-size energy subsets resolves all actual
onsite and bond charges and their energy. Every circuit at the first
physical return has a positive signed correlation within its classes. -/
theorem first_return_local_responses :
    ∀ᶠ k : ℕ in atTop, ∀ ω : PathPauliDisorder,
      let K := k+3
      let n := 2^(k+1)
      let h := pathPauliDisorderShell ω (k+1)
      let H := generator h
      let σ := Iterated.crossing H (nearHilbertContinuousCircuitBudget K) 0
      let V := H.2.isHermitian.eigenvectorUnitary
      let E := H.2.isHermitian.eigenvalues
      let F := (univ : Finset (Fin K → Bool)).powersetCard (2*n)
      let w := (2:ℕ)^(bits K)
      let M := (2*w*(2*n)+1)^Fintype.card (PathLabel (k+1))
      (M:ℝ)≤(101/100:ℝ)^(2^K) ∧ ∃ label : Finset (Fin K → Bool) → Fin M,
        (∀ S∈F, ∀ T∈F, label S=label T →
          (∀ l, |(w:ℝ)*((∑ i ∈ S, localMean h l i)-(∑ i ∈ T, localMean h l i))|≤1) ∧
          |(w:ℝ)*((∑ i ∈ S, E i)-(∑ i ∈ T, E i))|≤∑ l, |h l|) ∧
        ∀ s : ℕ, let v := firstVisit H σ s (1/10)
          let p (i) := Complex.exp (((-v*E i:ℝ):ℂ)*Complex.I)
          (∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ v∈laboratoryDates H C.eval (1/10)) ∧
          ∀ C : TwoQubitCircuit K, v∈laboratoryDates H C.eval (1/10) →
            (1/2:ℝ)*((4*n).choose (2*n):ℝ)^2*(199/200)^(4*n) ≤
              M*matched F label (amplitude (star (V⁻¹*C.eval*V).val) p) n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp response_price
  filter_upwards [first_return_matched,eventually_ge_atTop N] with k hk hlarge
  intro ω K n h H σ V E F w M
  have hd : 2^K=4*n := by dsimp only [n,K]; rw [show k+3=(k+1)+2 by omega,pow_add]; ring
  have hr : Fintype.card (PathLabel (k+1))≤12*K := by
    simp only [PathLabel,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,K]
    omega
  have hM : (M:ℝ)≤(101/100:ℝ)^(2^K) := hN K (by dsimp [K]; omega) _ hr (2*n) (hd ▸ by omega)
  obtain ⟨label,hlabel⟩ := common_grid (localMean h) (local_bound h) (2*n) w
  refine ⟨hM,label,?_,?_⟩
  · intro S hS T hT he
    have hm := hlabel S hS T hT he
    exact ⟨hm,energy_resolution h w S T hm⟩
  intro s v p
  obtain ⟨hvisit,hfit⟩ := hk ω s
  exact ⟨hvisit,fun C hc => hfit C hc M (hd ▸ hM) label⟩

#print axioms first_return_local_responses
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
