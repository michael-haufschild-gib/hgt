import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.PhysicalTests
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CoefficientTests

/-! # Relative phases over the sampled field at prescribed null sets of dates -/

open Set Filter MeasureTheory Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open NestedPrefixes SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section

/-- A coefficient polynomial in the sole sampled variable becomes an
ordinary univariate complex polynomial before the variable is observed. -/
private def lineCoefficient (F : Subfield ℂ) : MvPolynomial (Fin 1) F →+* ℂ[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp F.subtype) (fun _ => Polynomial.X)

private theorem eval_lineCoefficient (F : Subfield ℂ) (y : ℝ) :
    (Polynomial.evalRingHom (y:ℂ)).comp (lineCoefficient F) =
      (MvPolynomial.aeval (R:=F) (fun _ : Fin 1 => (y:ℂ))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [lineCoefficient]
    rfl
  · intro i
    simp [lineCoefficient]

/-- After the exterior has been revealed it may specify both a countable
coefficient field and a null set of observation dates. Almost every
remaining longitudinal field makes all relative phases independent over
the enlarged field at every nonzero date in that set. -/
theorem gaussian_null_date_phase_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r : Config k) (F : Subfield ℂ) [Countable F],
      ∀ S : Set ℝ, volume S=0 → ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ∀ t∈S, t≠0 →
        AlgebraicIndependent (sampledField F (fun _ : Fin 1 => y)) (fieldPhaseValue (fieldGaps ω k r) t y) := by
  filter_upwards [gaussian_null_date_polynomial] with ω hw k r F hF S hS
  letI : Countable F := hF
  letI : Countable (MvPolynomial (Fin 1) F) := AddMonoidAlgebra.coeff_injective.countable
  let P := MvPolynomial {i : Config k // i≠r} (MvPolynomial (Fin 1) F)
  letI : Countable P := AddMonoidAlgebra.coeff_injective.countable
  let ψ := lineCoefficient F
  have h (q : P) : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), q.map ψ≠0 → ∀ t∈S, t≠0 →
      (q.map ψ).eval₂ (Polynomial.evalRingHom (y:ℂ)) (fieldPhaseValue (fieldGaps ω k r) t y)≠0 := by
    by_cases hq : q.map ψ=0
    · exact .of_forall fun _ hne => (hne hq).elim
    · exact (hw k r S hS _ hq).mono fun _ hy _ => hy
  filter_upwards [ae_all_iff.mpr h] with y hy t ht ht0
  apply independent_of_sampled_tests F
  intro q hq
  have hne : q.map ψ≠0 := by
    intro hz
    apply hq
    rw [←eval_lineCoefficient,←MvPolynomial.map_map,hz,map_zero]
  have he := hy q hne t ht ht0
  rwa [MvPolynomial.eval₂_map,eval_lineCoefficient] at he

#print axioms gaussian_null_date_phase_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
