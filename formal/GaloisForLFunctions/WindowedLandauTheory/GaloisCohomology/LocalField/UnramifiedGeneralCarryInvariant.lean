import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedRelativeBrauerInvariant
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCarryCohomologyCharacter
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RelativeUnitCarryCocycles
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! For an unramified extension, the invariant of a carry class is
the base valuation times the character value on Frobenius. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology GroundTheory.LocalField GroundTheory.GroupCoh
open GaloisForLFunctions.HTGeometry.ABHN

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (he : ramificationIndex K L = 1) {n : ℕ} [NeZero n]

theorem unramifiedInv_carry (χ : Additive Gal(L/K) →+ ZMod n) (a : Kˣ) :
    unramifiedInv K L he (h2GalUnitsAddEquiv K L ((H2π _).hom (carryUnitsCocycle χ a))) =
      ord (a : K) • QZ.zmodToQZ n (χ (Additive.ofMul (frobenius K L he))) := by
  let A := Rep.trivial ℤ Gal(L/K) ℤ
  let z : cocycles₂ A := ⟨fun p => (cyclicCarry n (χ (Additive.ofMul p.1))
    (χ (Additive.ofMul p.2)) : ℤ), by
      rw [mem_cocycles₂_iff]
      intro g h j
      simp only [A, ofMul_mul, map_add, ← Nat.cast_add]
      exact congrArg (fun k : ℕ => (k : ℤ))
        (cyclicCarry_cocycle n (χ (Additive.ofMul g)) (χ (Additive.ofMul h))
          (χ (Additive.ofMul j))).symm⟩
  let c := cocycles₂IntRepAddEquiv (galUnitsHom K L) (carryUnitsCocycle χ a)
  have hc : mapCocycles₂ (MonoidHom.id Gal(L/K)) (unitsValuation K L) c = ord (a : K) • z := by
    apply Subtype.ext
    funext p
    change unitsOrd L (cyclicCarry n (χ (Additive.ofMul p.1)) (χ (Additive.ofMul p.2)) •
      Additive.ofMul (Units.map (algebraMap K L : K →* L) a)) =
      ord (a : K) * (cyclicCarry n (χ (Additive.ofMul p.1)) (χ (Additive.ofMul p.2)) : ℤ)
    rw [map_nsmul, unitsOrd_ofMul, Units.coe_map]
    change cyclicCarry n (χ (Additive.ofMul p.1)) (χ (Additive.ofMul p.2)) •
      ord (algebraMap K L (a : K)) = _
    rw [ord_algebraMap K L, he, Nat.cast_one, one_mul, nsmul_eq_mul, mul_comm]
  rw [unramifiedInv_apply, h2GalUnitsAddEquiv_H2_class, h2Valuation,
    groupCohomology.functor_map, H2π_comp_map_apply]
  change QZ.toAddCircle.symm (h2IntAddEquiv Gal(L/K)
    ((H2π A).hom (mapCocycles₂ (MonoidHom.id Gal(L/K)) (unitsValuation K L) c))
    (Additive.ofMul (frobenius K L he))) = _
  rw [hc, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul,
    intCharacter_of_carry χ z (fun _ _ => rfl)]
  let q := QZ.zmodToQZ n (χ (Additive.ofMul (frobenius K L he)))
  change ord (a : K) • QZ.toAddCircle.symm (QZ.toAddCircle q) = ord (a : K) • q
  rw [QZ.toAddCircle.symm_apply_apply]

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.unramifiedInv_carry
