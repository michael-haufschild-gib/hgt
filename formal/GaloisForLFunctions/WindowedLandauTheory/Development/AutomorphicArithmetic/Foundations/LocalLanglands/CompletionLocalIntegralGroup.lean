import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalIntegralMatrices

/-! The integral general linear group of a finite completion is the
integral group defined by any compatible valuation. -/

open NumberField IsDedekindDomain WindowedLandauTheory.UG ValuativeRel
open scoped ValuativeRel WithZero

namespace WindowedLandauTheory.UG.P

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

/-- The integral subgroup defined by a compatible valuation agrees
with the integral subgroup of the finite completion. -/
theorem completion_localIntegralGL_eq {n : Type} [Fintype n] [DecidableEq n]
    [ValuativeRel (v.adicCompletion F)]
    [(Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).Compatible] :
    GlobalTheory.GLp.localIntegralGL (n := n) (v.adicCompletion F) = GLint n (Ov F v) := by
  have hO : (𝒪[v.adicCompletion F] : Subring (v.adicCompletion F)) = Ov F v := by
    ext x
    change valuation (v.adicCompletion F) x ≤ 1 ↔ x ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    have h := ValuativeRel.isEquiv (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
      (valuation (v.adicCompletion F)) x 1
    simpa only [map_one] using h.symm
  rw [← hO]
  exact GlobalTheory.GLp.localIntegralGL_eq_range _

end WindowedLandauTheory.UG.P

#print axioms WindowedLandauTheory.UG.P.completion_localIntegralGL_eq
