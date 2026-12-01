import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitInflation

/-! A finite relative cocycle inflates by restricting each automorphism and mapping its unit to the ambient field. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology IntermediateField

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]

theorem exists_cocycle_brauerInflation (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]
    (c : cocycles₂ (galUnits.{0} F E)) :
    ∃ z : cocycles (galUnits.{0} F Ω) 2,
      (brauerInflation E).hom ((H2π _).hom c) = cohomologyπ _ 2 z ∧
      ∀ v : Fin 2 → Gal(Ω/F), cochainOf _ (cocycleι _ 2 z) v =
        (unitsRestrictHom E).hom (c (AlgEquiv.restrictNormalHom E (v 0),
          AlgEquiv.restrictNormalHom E (v 1))) := by
  refine ⟨HomologicalComplex.cyclesMap (unitsInflationCochains E) 2 ((isoCocycles₂ _).inv c),
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (unitsInflationCochains E) 2) _,
    fun v => ?_⟩
  have e := congrArg (fun φ => φ.hom ((isoCocycles₂ _).inv c))
    (HomologicalComplex.cyclesMap_i (unitsInflationCochains E) 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  change ((cochainsComplexι (galUnits.{0} F Ω)).f 2).hom
    (((cochainsComplex (galUnits.{0} F Ω)).iCycles 2).hom _) v = _
  rw [e, unitsInflationCochains_f_hom_apply, isoCocycles₂_inv_comp_iCocycles_apply]
  rfl

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_cocycle_brauerInflation
