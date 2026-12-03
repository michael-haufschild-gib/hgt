import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCochainInflation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps

/-! For an open normal subgroup, continuous inflation agrees with
inflation from the ordinary cohomology of the discrete quotient. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (U : OpenNormalSubgroup G)

theorem cohomologyInfl_eq_comparison_comp_inflation (n : ℕ) :
    cohomologyInfl A (U : Subgroup G) n =
      cohomologyToGroupCohomology (A.quotientToInvariants (U : Subgroup G)) n ≫ inflation A U n := by
  unfold cohomologyInfl cohomologyMapAlong cohomologyToGroupCohomology inflation
  refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n)
  congr 1

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cohomologyInfl_eq_comparison_comp_inflation
