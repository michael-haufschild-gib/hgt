import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCartanDecomposition
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalValuativeSecondCountable
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! The additive Haar modulus of powers of a local uniformizer. -/

noncomputable section

open MeasureTheory ValuativeRel
open scoped NNReal ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def diagonalHaarValue (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (a : ℤ) : ℝ≥0 :=
  distribHaarChar K (Units.mk0 (localUniformizer K) (localUniformizer_ne_zero K) ^ a)

theorem diagonalHaarValue_ne_zero (a : ℤ) : diagonalHaarValue K a ≠ 0 :=
  (distribHaarChar_pos (A := K) (g := Units.mk0 (localUniformizer K) (localUniformizer_ne_zero K) ^ a)).ne'

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.diagonalHaarValue_ne_zero
