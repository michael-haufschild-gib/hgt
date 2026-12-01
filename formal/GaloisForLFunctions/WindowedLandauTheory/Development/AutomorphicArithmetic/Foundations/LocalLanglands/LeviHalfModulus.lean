import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.CompletionAbsolutePower
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Normalized parabolic induction twists the Levi representation
by the product of half powers of the normalized block determinants. -/

noncomputable section

open Matrix NumberField IsDedekindDomain GlobalTheory.Reciprocity

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] {m : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (d : Fin m → ℕ)

local notation "L" => HeightOneSpectrum.adicCompletion F v

/-- Exponent of the normalized modulus at the indicated Levi factor. -/
def halfModulusExponent (i : Fin m) : ℝ :=
  ((∑ j ∈ Finset.univ.filter (i < ·), (d j : ℝ)) -
    (∑ j ∈ Finset.univ.filter (· < i), (d j : ℝ))) / 2

/-- The product of the normalized absolute-value powers on the Levi. -/
def leviHalfModulus : (∀ i : Fin m, GL (Fin (d i)) L) →* ℂˣ where
  toFun g := ∏ i, completionAbsPow v (halfModulusExponent d i) ((g i).det)
  map_one' := by simp
  map_mul' g t := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.leviHalfModulus
