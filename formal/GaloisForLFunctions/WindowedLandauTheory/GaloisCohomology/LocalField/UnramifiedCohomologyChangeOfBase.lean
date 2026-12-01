import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedInvariantRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisTowerInflationExactness

/-! Extending the base by a degree divisible by the unramified degree kills the inflated class. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology GroundTheory.LocalField ValuativeRel

section Compare

variable (K K' L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsUnramified K L] [Field K'] [Field L'] [Algebra K K'] [Algebra K L'] [Algebra K' L']
  [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L'] [Normal K L]

theorem h2GalUnitsAddEquiv_unitsRes_unitsInfl (y : groupCohomology (galUnits K L) 2) :
    h2GalUnitsAddEquiv K' L' ((unitsInfl K L L' 2 ≫ unitsRes K K' L' 2).hom y) =
      (unitsResH2 K K' L L').hom (h2GalUnitsAddEquiv K L y) := by
  refine H2_induction_on y fun c => ?_
  rw [h2GalUnitsAddEquiv_H2_class, unitsInfl, unitsInflationTower, unitsRes, ← groupCohomology.map_comp]
  have h1 := congrArg (fun h => ModuleCat.Hom.hom h c) (groupCohomology.H2π_comp_map
    ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp (galRestrictScalars K K' L'))
    ((Rep.resFunctor (galRestrictScalars K K' L')).map (unitsInclHom K L L') ≫
      unitsResScalarsHom K K' L'))
  have h2 := congrArg (fun h => ModuleCat.Hom.hom h (cocycles₂IntRepAddEquiv (galUnitsHom K L) c))
    (groupCohomology.H2π_comp_map (galRestrict K K' L L') (unitsResHom K K' L L'))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [h1, h2, h2GalUnitsAddEquiv_H2_class]
  rfl

variable [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [ValuativeRel L']
  [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [ValuativeExtension K K']
  [ValuativeExtension K' L'] [ValuativeExtension L L'] [FiniteDimensional K K']
  [FiniteDimensional K' L'] [IsUnramified K' L']

local notation "e₁" => IsUnramified.ramificationIndex_eq_one (K := K) (L := L)
local notation "e₂" => IsUnramified.ramificationIndex_eq_one (K := K') (L := L')

theorem unitsInfl_comp_unitsRes_eq_zero (h : Module.finrank K L ∣ Module.finrank K K') :
    unitsInfl K L L' 2 ≫ unitsRes K K' L' 2 = 0 := by
  ext y
  apply (h2GalUnitsAddEquiv K' L').injective
  rw [h2GalUnitsAddEquiv_unitsRes_unitsInfl, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  apply unramifiedInv_injective K' L' e₂
  rw [unramifiedInv_unitsResH2, map_zero]
  obtain ⟨m, hm⟩ := h
  have hz := (mem_range_unramifiedInv_iff K L e₁ (unramifiedInv K L e₁ (h2GalUnitsAddEquiv K L y))).1
    ⟨_, rfl⟩
  rw [hm, mul_comm, mul_nsmul, smul_comm, hz, nsmul_zero]

end Compare

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.unitsInfl_comp_unitsRes_eq_zero
