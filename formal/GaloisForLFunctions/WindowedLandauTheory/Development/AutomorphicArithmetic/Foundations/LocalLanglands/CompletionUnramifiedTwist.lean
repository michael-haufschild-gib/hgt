import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionCentralCharacterClass
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.LocalAbsPowerCharacter
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeterminantNormMatching

/-! Real unramified twists add their exponents. Subtracting the
central norm exponent gives an irreducible class constant along
each real unramified twist family. -/

noncomputable section

open NumberField IsDedekindDomain Representation
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.Reciprocity GlobalTheory.WeilDeligne GlobalTheory.PRep

namespace GlobalTheory.GLp.IrrGL

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

def unramifiedTwist (v : HeightOneSpectrum (𝓞 E)) (x : IrrGL (v.adicCompletion E)) (s : ℝ) :
    IrrGL (v.adicCompletion E) := x.detTwist (completionAbsPow v s) (isOpen_ker_completionAbsPow v s)

@[simp] theorem rank_unramifiedTwist (x : IrrGL Fv) (s : ℝ) : (x.unramifiedTwist v s).1 = x.1 := rfl

@[simp] theorem unramifiedTwist_zero (x : IrrGL Fv) : x.unramifiedTwist v 0 = x := by
  unfold unramifiedTwist
  have h (χ : Fvˣ →* ℂˣ) (hχ : IsOpen (χ.ker : Set Fvˣ)) (e : χ = 1) :
      x.detTwist χ hχ = x := by
    subst χ
    exact detTwist_one x hχ
  exact h _ _ (completionAbsPow_zero v)

theorem unramifiedTwist_add (x : IrrGL Fv) (s t : ℝ) :
    (x.unramifiedTwist v s).unramifiedTwist v t = x.unramifiedTwist v (s + t) := by
  unfold unramifiedTwist
  have hχ := isOpen_ker_completionAbsPow v s
  have hψ := isOpen_ker_completionAbsPow v t
  rw [detTwist_mul _ _ _ _ _ (isOpen_ker_mul _ _ hχ hψ)]
  exact x.detTwist_congr (isOpen_ker_mul _ _ hχ hψ)
    (isOpen_ker_completionAbsPow v (s + t)) (completionAbsPow_add v s t).symm

def centralNormExponent (α : Weil h →* Fvˣ) (x : IrrGL Fv) : ℝ :=
  determinantNormExponent ((x.centralCharacter v).comp α) x.1

theorem centralNormExponent_unramifiedTwist {α : Weil h →* Fvˣ} (hα : IsLocalArtin E Ω α)
    (x : IrrGL Fv) (hx : 0 < x.1) (s : ℝ) :
    centralNormExponent α (x.unramifiedTwist v s) = centralNormExponent α x + s := by
  unfold centralNormExponent
  rw [rank_unramifiedTwist]
  have hc : ((x.unramifiedTwist v s).centralCharacter v).comp α =
      (x.centralCharacter v).comp α * (unrChar h (qPow v s)) ^ x.1 := by
    unfold unramifiedTwist
    rw [centralCharacter_detTwist]
    rw [← completionAbsPow_comp_inverseArtin hα]
    apply MonoidHom.ext
    intro a
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.pow_apply]
  rw [hc]
  exact determinantNormExponent_mul_unramified _ hx s

def unitaryCentralNormalization (α : Weil h →* Fvˣ) (x : IrrGL Fv) : IrrGL Fv :=
  x.unramifiedTwist v (-centralNormExponent α x)

theorem unitaryCentralNormalization_unramifiedTwist {α : Weil h →* Fvˣ} (hα : IsLocalArtin E Ω α)
    (x : IrrGL Fv) (hx : 0 < x.1) (s : ℝ) :
    unitaryCentralNormalization α (x.unramifiedTwist v s) = unitaryCentralNormalization α x := by
  unfold unitaryCentralNormalization
  rw [centralNormExponent_unramifiedTwist hα x hx s, unramifiedTwist_add]
  congr 1
  ring

end GlobalTheory.GLp.IrrGL

#print axioms GlobalTheory.GLp.IrrGL.unitaryCentralNormalization_unramifiedTwist
