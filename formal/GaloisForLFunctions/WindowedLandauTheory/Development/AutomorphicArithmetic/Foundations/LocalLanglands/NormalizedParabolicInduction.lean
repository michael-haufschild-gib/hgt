import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviCoordinates
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ExternalTensorRepresentation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothParabolicInduction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothRepresentationScalarTwist
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LeviHalfModulus

/-! Normalized parabolic induction of a product of representations
uses the Levi projection and the square-root modulus character.
The exponent at a block is half the difference of the dimensions
to its right and to its left. -/

noncomputable section

open Matrix NumberField IsDedekindDomain Representation
open GlobalTheory.Reciprocity
open scoped Classical TensorProduct

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
  (v : HeightOneSpectrum (𝓞 F))

local notation "L" => HeightOneSpectrum.adicCompletion F v

variable (d : Fin m → ℕ) (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

section Actions

variable {V : Fin m → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The Levi representation inflated and twisted by the half modulus. -/
def normalizedParabolicAction (ρ : ∀ i, Representation ℂ (GL (Fin (d i)) L) (V i)) :
    Representation ℂ (blockParabolic L (parabolicLabel d e)) (⨂[ℂ] i, V i) :=
  Representation.scalarTwist
    ((Representation.externalTensor ρ).comp (coordinateLevi v d e))
    ((leviHalfModulus v d).comp (coordinateLevi v d e))

def normalizedParabolicInduction (ρ : ∀ i, Representation ℂ (GL (Fin (d i)) L) (V i)) :
    Representation ℂ (GL (Fin n) L)
      ((Representation.coind (blockParabolic L (parabolicLabel d e)).subtype
        (normalizedParabolicAction (V := V) v d e ρ)).smoothVectors) :=
  Representation.smoothInduction (V := ⨂[ℂ] i, V i) (blockParabolic L (parabolicLabel d e)).subtype
    (normalizedParabolicAction (V := V) v d e ρ)

end Actions

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.normalizedParabolicInduction
