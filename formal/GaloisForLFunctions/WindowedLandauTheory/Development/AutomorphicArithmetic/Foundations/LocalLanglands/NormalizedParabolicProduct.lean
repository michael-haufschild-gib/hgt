import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.NormalizedParabolicInduction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalGLIrreducibleClass

/-! Normalized induction applied to the chosen representatives of irreducible classes. -/

noncomputable section

open Matrix NumberField IsDedekindDomain Representation
open scoped Classical TensorProduct

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] {n m : ℕ} (v : HeightOneSpectrum (𝓞 F))

local notation "L" => HeightOneSpectrum.adicCompletion F v

def normalizedProductAction (x : Fin m → IrrGL (v.adicCompletion F))
    (e : (Σ i : Fin m, Fin (x i).1) ≃ Fin n) :
    Representation ℂ (blockParabolic L (parabolicLabel (fun i => (x i).1) e))
      (⨂[ℂ] i, (x i).2.rep.V) :=
  @normalizedParabolicAction F _ _ n m v (fun i => (x i).1) e
    (fun i => (x i).2.rep.V) (fun i => (x i).2.rep.acg) (fun i => (x i).2.rep.mod)
    (fun i => (x i).2.rep.ρ)

/-- Smooth normalized parabolic induction of the specified factors. -/
def prodIrr (x : Fin m → IrrGL (v.adicCompletion F))
    (e : (Σ i : Fin m, Fin (x i).1) ≃ Fin n) :=
  Representation.smoothInduction (V := ⨂[ℂ] i, (x i).2.rep.V)
    (blockParabolic L (parabolicLabel (fun i => (x i).1) e)).subtype
    (normalizedProductAction v x e)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.prodIrr
