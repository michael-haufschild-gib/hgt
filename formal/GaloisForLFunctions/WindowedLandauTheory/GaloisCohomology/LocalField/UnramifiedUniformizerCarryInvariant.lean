import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedRelativeBrauerInvariant
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCarryCohomologyCharacter
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RelativeUnitCarryCocycles
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! The carry class of a base uniformizer has invariant equal to the character value on Frobenius. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology GroundTheory.LocalField GroundTheory.GroupCoh
open GaloisForLFunctions.HTGeometry.ABHN

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (he : ramificationIndex K L = 1) {n : ℕ} [NeZero n]

theorem unramifiedInv_uniformizer_carry (χ : Additive Gal(L/K) →+ ZMod n) (a : Kˣ)
    (ha : ord (a : K) = 1) :
    unramifiedInv K L he (h2GalUnitsAddEquiv K L ((H2π _).hom (carryUnitsCocycle χ a))) =
      QZ.zmodToQZ n (χ (Additive.ofMul (frobenius K L he))) := by
  let c := cocycles₂IntRepAddEquiv (galUnitsHom K L) (carryUnitsCocycle χ a)
  let z := mapCocycles₂ (MonoidHom.id Gal(L/K)) (unitsValuation K L) c
  have hz (g h : Gal(L/K)) :
      z (g, h) = (cyclicCarry n (χ (Additive.ofMul g)) (χ (Additive.ofMul h)) : ℤ) := by
    change unitsOrd L (cyclicCarry n (χ (Additive.ofMul g)) (χ (Additive.ofMul h)) •
      Additive.ofMul (Units.map (algebraMap K L : K →* L) a)) = _
    rw [map_nsmul, unitsOrd_ofMul, Units.coe_map]
    change cyclicCarry n (χ (Additive.ofMul g)) (χ (Additive.ofMul h)) •
      ord (algebraMap K L (a : K)) = _
    rw [ord_algebraMap K L, he, ha]
    simp
  rw [unramifiedInv_apply, h2GalUnitsAddEquiv_H2_class, h2Valuation,
    groupCohomology.functor_map, H2π_comp_map_apply, intCharacter_of_carry χ z hz]
  exact QZ.toAddCircle.symm_apply_apply _

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.unramifiedInv_uniformizer_carry
