import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitInflation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps

/-! At a finite level, continuous unit inflation factors through ordinary
group cohomology using the inclusion of locally constant cochains. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem cohomologyToGroupCohomology_comp_unitsInflation
    (E : IntermediateField K L) [FiniteDimensional K E] [Normal K E] (n : ℕ) :
    cohomologyToGroupCohomology (galUnits.{0} K E) n ≫ unitsInflation E n =
      cohomologyMapAlong (AlgEquiv.restrictNormalHom E)
        (InfiniteGalois.restrictNormalHom_continuous E) (unitsRestrictHom E) n := by
  have h : cochainsComplexι (galUnits.{0} K E) ≫ unitsInflationCochains E =
      cochainsMapAlong (AlgEquiv.restrictNormalHom E)
        (InfiniteGalois.restrictNormalHom_continuous E) (unitsRestrictHom E) := by
    ext m x : 3
    apply Subtype.ext
    rfl
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun f => HomologicalComplex.homologyMap f n) h)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cohomologyToGroupCohomology_comp_unitsInflation
