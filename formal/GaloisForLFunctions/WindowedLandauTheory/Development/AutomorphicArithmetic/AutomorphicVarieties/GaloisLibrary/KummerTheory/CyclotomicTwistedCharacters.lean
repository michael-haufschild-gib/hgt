import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicCharacterAction

/-! Cyclotomic twists on additive characters and on their dual have
opposite exponents. Their pairing is invariant. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.Tower

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (l : ℕ) [Fact l.Prime] (N : ℕ)

private def twistByUnits {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (χ : G →* Rˣ) : Representation R G M where
  toFun g := (χ g : R) • ρ g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

def cyclotomicCharacterTwist (e : ℤ) :
    Representation ℤ_[l] (G F Ω) (cyclotomicCharacterModule (F := F) (Ω := Ω) l N) :=
  twistByUnits (cyclotomicCharacterRepresentation l N) (cycZ F Ω l ^ (-e))

def cyclotomicDualTwist (e : ℤ) : Representation ℤ_[l] (G F Ω) (XN l F Ω N) :=
  twistByUnits (cyclotomicDualRepresentation l N) (cycZ F Ω l ^ e)

theorem cyclotomicCharacterTwist_apply (e : ℤ) (g : G F Ω)
    (χ : cyclotomicCharacterModule (F := F) (Ω := Ω) l N) :
    cyclotomicCharacterTwist l N e g χ =
      ((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • cyclotomicCharacterRepresentation l N g χ := rfl

theorem cyclotomicCharacterTwist_eval (e : ℤ) (g : G F Ω)
    (χ : cyclotomicCharacterModule (F := F) (Ω := Ω) l N) (u : (cycZ F Ω l).ker) :
    (cyclotomicCharacterTwist l N e g χ).val u =
      ((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • χ.val (characterConjugation _ g u) := rfl

theorem cyclotomicDualTwist_apply (e : ℤ) (g : G F Ω) :
    cyclotomicDualTwist l N e g =
      ((cycZ F Ω l g ^ e : ℤ_[l]ˣ) : ℤ_[l]) • cyclotomicDualRepresentation l N g := rfl

theorem cyclotomicDualTwist_apply_apply (e : ℤ) (g : G F Ω) (x : XN l F Ω N)
    (χ : cyclotomicCharacterModule (F := F) (Ω := Ω) l N) :
    cyclotomicDualTwist l N e g x χ = x (cyclotomicCharacterTwist l N e g⁻¹ χ) := by
  rw [cyclotomicDualTwist_apply, cyclotomicCharacterTwist_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, cyclotomicDualRepresentation_apply,
    map_inv (cycZ F Ω l), inv_zpow', neg_neg]

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.cyclotomicDualTwist_apply_apply
