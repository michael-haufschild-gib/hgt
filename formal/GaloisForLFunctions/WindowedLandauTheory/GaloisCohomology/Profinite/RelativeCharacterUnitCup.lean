import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCharacterCarry
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RelativeUnitCarryCocycles
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisUnitRefinement

/-! Pair rational characters with base-field units in relative Galois
cohomology. The pairing is additive and commutes with inflation. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology

variable (K L : Type) [Field K] [Field L] [Algebra K L]

def relativeFixedUnit : Additive Kˣ →+ (galUnits.{0} K L).ρ.invariants where
  toFun a := ⟨Additive.ofMul (Units.map (algebraMap K L : K →* L) a.toMul), fun g => by
    apply Additive.toMul.injective
    apply Units.ext
    exact g.commutes (a.toMul : K)⟩
  map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one (Units.map (algebraMap K L : K →* L))))
  map_add' a b := Subtype.ext (congrArg Additive.ofMul
    (map_mul (Units.map (algebraMap K L : K →* L)) a.toMul b.toMul))

noncomputable def relativeCharacterUnitCup (χ : Additive Gal(L/K) →+ QZ) :
    Additive Kˣ →+ groupCohomology (galUnits.{0} K L) 2 :=
  (finiteCharacterCup (galUnits.{0} K L) (QZ.toAddCircle.toAddMonoidHom.comp χ)).comp
    (relativeFixedUnit K L)

noncomputable def relativeUnitCharacterCup (a : Kˣ) :
    (Additive Gal(L/K) →+ QZ) →+ groupCohomology (galUnits.{0} K L) 2 where
  toFun χ := relativeCharacterUnitCup K L χ (Additive.ofMul a)
  map_zero' := by
    let f := finiteCharacterCupCharacter (galUnits.{0} K L) (relativeFixedUnit K L (Additive.ofMul a))
    change f (QZ.toAddCircle.toAddMonoidHom.comp 0) = 0
    rw [AddMonoidHom.comp_zero, map_zero]
  map_add' χ ψ := by
    let f := finiteCharacterCupCharacter (galUnits.{0} K L) (relativeFixedUnit K L (Additive.ofMul a))
    change f (QZ.toAddCircle.toAddMonoidHom.comp (χ + ψ)) =
      f (QZ.toAddCircle.toAddMonoidHom.comp χ) + f (QZ.toAddCircle.toAddMonoidHom.comp ψ)
    rw [show QZ.toAddCircle.toAddMonoidHom.comp (χ + ψ) =
      QZ.toAddCircle.toAddMonoidHom.comp χ + QZ.toAddCircle.toAddMonoidHom.comp ψ from
        AddMonoidHom.ext fun x => map_add QZ.toAddCircle (χ x) (ψ x), map_add]

theorem relativeCharacterUnitCup_zmod {n : ℕ} [NeZero n] (c : Additive Gal(L/K) →+ ZMod n)
    (a : Kˣ) :
    relativeCharacterUnitCup K L ((QZ.zmodToQZ n).comp c) (Additive.ofMul a) =
      H2π _ (carryUnitsCocycle c a) := by
  change H2π _ (characterCupCocycle (galUnits.{0} K L)
    (QZ.toAddCircle.toAddMonoidHom.comp ((QZ.zmodToQZ n).comp c)) _) = _
  apply congrArg (fun z : cocycles₂ (galUnits.{0} K L) => H2π _ z)
  apply Subtype.ext
  funext ⟨g,h⟩
  change charCocycle (QZ.toAddCircle.toAddMonoidHom.comp ((QZ.zmodToQZ n).comp c)) (g,h) •
    (relativeFixedUnit K L (Additive.ofMul a)).val = _
  rw [charCocycle_zmodToQZ, natCast_zsmul]
  rfl

variable (M : Type) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Normal K L]

theorem unitsInflationTower_relativeCharacterUnitCup
    (χ : Additive Gal(L/K) →+ QZ) (a : Additive Kˣ) :
    (unitsInflationTower K L M 2).hom (relativeCharacterUnitCup K L χ a) =
      relativeCharacterUnitCup K M
        (χ.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L).toAdditive) a := by
  unfold unitsInflationTower relativeCharacterUnitCup
  simp only [AddMonoidHom.comp_apply]
  rw [finiteCharacterCup_map]
  congr 1
  apply Subtype.ext
  change Additive.ofMul (Units.map (algebraMap L M : L →* M)
    (Units.map (algebraMap K L : K →* L) a.toMul)) =
    Additive.ofMul (Units.map (algebraMap K M : K →* M) a.toMul)
  apply Additive.toMul.injective
  apply Units.ext
  exact (IsScalarTower.algebraMap_apply K L M (a.toMul : K)).symm

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.relativeCharacterUnitCup_zmod
#print axioms GroundTheory.ProfCoh.unitsInflationTower_relativeCharacterUnitCup
