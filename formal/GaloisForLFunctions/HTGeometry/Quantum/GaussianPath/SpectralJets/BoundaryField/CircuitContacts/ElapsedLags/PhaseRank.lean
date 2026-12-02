import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PhysicalClocks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FieldRank

/-! # Full phase rank at null lags away from the exceptional secants -/

open Filter Set MeasureTheory Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open NestedPrefixes SelectedDates.DifferentialPhases.AnalyticDates
open private lineCoefficient eval_lineCoefficient from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FieldRank
noncomputable section

/-- The closing winding and its ordered pair can be specified after all
other couplings are known. Outside their exceptional secants a null set
of elapsed lags has full relative phase rank almost surely in the field. -/
theorem gaussian_closing_clock_phase_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r i j : Config k), i≠j →
      ∀ (F : Subfield ℂ) [Countable F] (κ : ℝ) (S : Set ℝ), volume S=0 →
      let a y := orderedBoundaryEnergy ω k y i-orderedBoundaryEnergy ω k y j
      let w := fieldGaps ω k r
      ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ∀ d∈S \ exceptionalLags κ a w,
        AlgebraicIndependent (sampledField F (fun _ : Fin 1 => y)) (fieldPhaseValue w (κ/a y-d) y) := by
  filter_upwards [gaussian_closing_clock_tests] with ω hw k r i j hij F hF κ S hS
  intro a w
  letI : Countable F := hF
  letI : Countable (MvPolynomial (Fin 1) F) := AddMonoidAlgebra.coeff_injective.countable
  let P := MvPolynomial {l : Config k // l≠r} (MvPolynomial (Fin 1) F)
  letI : Countable P := AddMonoidAlgebra.coeff_injective.countable
  let ψ := lineCoefficient F
  have h (q : P) : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), q.map ψ≠0 → ∀ d∈S \ exceptionalLags κ a w,
      (q.map ψ).eval₂ (Polynomial.evalRingHom (y:ℂ)) (fieldPhaseValue w (κ/a y-d) y)≠0 := by
    by_cases hq : q.map ψ=0
    · exact .of_forall fun _ hn => (hn hq).elim
    · exact (hw k r i j hij κ S hS _ hq).mono fun _ hy _ => hy
  filter_upwards [ae_all_iff.mpr h] with y hy d hd
  apply independent_of_sampled_tests F
  intro q hq
  have hne : q.map ψ≠0 := by
    intro hz
    apply hq
    rw [←eval_lineCoefficient,←MvPolynomial.map_map,hz,map_zero]
  have he := hy q hne d hd
  rwa [MvPolynomial.eval₂_map,eval_lineCoefficient] at he

#print axioms gaussian_closing_clock_phase_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
