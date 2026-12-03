import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerMapAlongInflation

/-! Inflating a relative character–unit cup to the absolute Brauer
group commutes with changing fields and restricting the character. -/

namespace GroundTheory.ProfCoh

open CategoryTheory IntermediateField

noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  (E : IntermediateField K L) [Normal K E] [FiniteDimensional K E]

def inflatedCharacterUnitCup (χ : Additive Gal(E/K) →+ QZ) :
    Additive Kˣ →+ galoisBrauerGroup K L :=
  (brauerInflation E).hom.toAddMonoidHom.comp (relativeCharacterUnitCup K E χ)

variable {F M : Type} [Field F] [Field M]
  [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M] [IsGalois F M]
  (N : IntermediateField F M) [Normal F N] [FiniteDimensional F N]
  [Algebra K N] [IsScalarTower K F N]
  (e : L →ₐ[K] M) (q : E →ₐ[K] N)

theorem brauerMapAlong_inflatedCharacterUnitCup (hq : ∀ x : E, (q x : M) = e (x : L))
    (χ : Additive Gal(E/K) →+ QZ) (a : Kˣ) :
    (brauerMapAlong K F L M e).hom (inflatedCharacterUnitCup E χ (Additive.ofMul a)) =
      inflatedCharacterUnitCup N (χ.comp (galRestrictAlong K F E N q).toAdditive)
        (Additive.ofMul (Units.map (algebraMap K F : K →* F) a)) := by
  change (brauerMapAlong K F L M e).hom
    ((brauerInflation E).hom (relativeCharacterUnitCup K E χ (Additive.ofMul a))) =
    (brauerInflation N).hom
      (relativeCharacterUnitCup F N (χ.comp (galRestrictAlong K F E N q).toAdditive)
        (Additive.ofMul (Units.map (algebraMap K F : K →* F) a)))
  rw [brauerMapAlong_brauerInflation K F L M E N q e hq,
    mapAlong_relativeCharacterUnitCup K F L M E N q χ a]

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerMapAlong_inflatedCharacterUnitCup
