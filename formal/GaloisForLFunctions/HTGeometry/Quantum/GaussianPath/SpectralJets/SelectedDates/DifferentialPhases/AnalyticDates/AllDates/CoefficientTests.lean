import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Analysis.Complex.Basic

/-! # Polynomial tests over a field of sampled coefficients -/

open MvPolynomial Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section
variable (F : Type*) [Field F] [Algebra F ℂ] {n : ℕ}

/-- Adjoin the sampled real coordinates to the prescribed coefficient field. -/
abbrev sampledField (x : Fin n → ℝ) := IntermediateField.adjoin F (range fun i => (x i:ℂ))

/-- Testing algebraic independence over the sampled field requires only
polynomials in the parameters. Its polynomial subalgebra has the same
independent families, and evaluation surjects onto that subalgebra. -/
theorem independent_of_sampled_tests {I : Type*} (x : Fin n → ℝ) (z : I → ℂ)
    : let φ := (aeval (R:=F) (fun i => (x i:ℂ))).toRingHom
      (∀ p : MvPolynomial I (MvPolynomial (Fin n) F), p.map φ≠0 → p.eval₂ φ z≠0) →
        AlgebraicIndependent (sampledField F x) z := by
  intro φ h
  apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
  rw [←MvPolynomial.aeval_range]
  let e := aeval (R:=F) (fun i => (x i:ℂ))
  apply algebraicIndependent_iff.mpr
  intro q hq
  obtain ⟨p,rfl⟩ := MvPolynomial.map_surjective e.rangeRestrict.toRingHom e.rangeRestrict_surjective q
  change (p.map e.rangeRestrict.toRingHom).eval₂ e.range.val.toRingHom z=0 at hq
  rw [eval₂_map] at hq
  have hz : p.map e.toRingHom=0 := by
    by_contra hn
    exact h p hn hq
  apply MvPolynomial.map_injective e.range.val.toRingHom Subtype.val_injective
  rw [MvPolynomial.map_map,map_zero]
  exact hz

#print axioms independent_of_sampled_tests
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
