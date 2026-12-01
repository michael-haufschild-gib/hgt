import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilGroupAtFinitePlace
import GaloisForLFunctions.HTGeometry.MilnorKTameValuation

/-! The normalized local absolute-value powers on a finite completion. -/

noncomputable section

open NumberField IsDedekindDomain Multiplicative WithZero GaloisForLFunctions.HTGeometry
open scoped WithZero
open GlobalTheory.WeilDeligne

namespace GlobalTheory.Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- A real power of the normalized local absolute value. -/
def completionAbsPow (v : HeightOneSpectrum (𝓞 K)) (s : ℝ) : (v.adicCompletion K)ˣ →* ℂˣ where
  toFun u := qPow v s ^ (-((tameValHom (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) u).toAdd)
  map_one' := by rw [map_one]; simp
  map_mul' u z := by rw [map_mul, toAdd_mul, neg_add, zpow_add]

@[simp] theorem completionAbsPow_zero (v : HeightOneSpectrum (𝓞 K)) : completionAbsPow v 0 = 1 := by
  apply MonoidHom.ext
  intro u
  change qPow v 0 ^ (-((tameValHom (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) u).toAdd) = 1
  rw [qPow_zero, one_zpow]

theorem completionAbsPow_add (v : HeightOneSpectrum (𝓞 K)) (s t : ℝ) :
    completionAbsPow v (s + t) = completionAbsPow v s * completionAbsPow v t := by
  apply MonoidHom.ext
  intro u
  let d := -((tameValHom (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) u).toAdd
  change qPow v (s + t) ^ d = qPow v s ^ d * qPow v t ^ d
  rw [qPow_add, mul_zpow]

end GlobalTheory.Reciprocity
