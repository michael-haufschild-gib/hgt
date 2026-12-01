import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedInvariantRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.UnitCohomologyScalarComparison

/-! Restriction of relative unit cohomology commutes with the comparison between integers and lifted integers. -/

namespace GroundTheory.ProfCoh

open CategoryTheory _root_.IntermediateField GroundTheory.LocalField ValuativeRel

section Bridge

variable (K K' L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsUnramified K L] [Field K'] [Field L'] [Algebra K K'] [Algebra K L'] [Algebra K' L']
  [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']

noncomputable def unitsResHomU :
    Rep.res (galRestrict K K' L L') (galUnits K L) ⟶ galUnits K' L' :=
  Rep.ofHom ⟨uliftIntLinearMap (A := Additive Lˣ) (B := Additive L'ˣ)
    (MonoidHom.toAdditive (Units.map ((algebraMap L L' : L →+* L') : L →* L'))), fun σ => by
      ext x
      exact algebraMap_galRestrict_apply K K' L L' σ _⟩

@[simp]
theorem unitsResHomU_hom_apply (x : Additive Lˣ) :
    ((Additive.toMul (α := L'ˣ) ((unitsResHomU K K' L L').hom x) : L'ˣ) : L') =
      algebraMap L L' ((Additive.toMul (α := Lˣ) x : Lˣ) : L) :=
  rfl

noncomputable abbrev unitsResH2Lift :
    groupCohomology (galUnits K L) 2 ⟶ groupCohomology (galUnits K' L') 2 :=
  groupCohomology.map (galRestrict K K' L L') (unitsResHomU K K' L L') 2

theorem h2GalUnitsAddEquiv_unitsResH2Lift (y : groupCohomology (galUnits K L) 2) :
    h2GalUnitsAddEquiv K' L' ((unitsResH2Lift K K' L L').hom y) =
      (unitsResH2 K K' L L').hom (h2GalUnitsAddEquiv K L y) := by
  refine groupCohomology.H2_induction_on y fun c => ?_
  have h1 := congrArg (fun h => ModuleCat.Hom.hom h c)
    (groupCohomology.H2π_comp_map (galRestrict K K' L L') (unitsResHomU K K' L L'))
  have h2 := congrArg (fun h => ModuleCat.Hom.hom h (cocycles₂IntRepAddEquiv (galUnitsHom K L) c))
    (groupCohomology.H2π_comp_map (galRestrict K K' L L') (unitsResHom K K' L L'))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [h1, h2GalUnitsAddEquiv_H2_class, h2GalUnitsAddEquiv_H2_class, h2]
  rfl

end Bridge

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.h2GalUnitsAddEquiv_unitsResH2Lift
