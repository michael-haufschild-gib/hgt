import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousShapiro
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AdditiveCohomologyMaps

/-! Corestriction is the coinduction trace through Shapiro. Its composite with restriction scales by the index. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits Topology

universe u

variable {k G : Type u} [CommRing k] [Group G]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G)

section Corestriction

variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem cohomologyRes_eq_coindUnit_shapiroMap (n : ℕ) :
    cohomologyRes A (U : Subgroup G) n =
      cohomologyMap (coindUnit (U : Subgroup G) A) n ≫
        shapiroMap U (Rep.res (U : Subgroup G).subtype A) n := by
  rw [← cohomologyMapAlong_identity_hom, shapiroMap, ← cohomologyMapAlong_comp]
  erw [coindUnit_comp_coindEvalOne]
  rfl

noncomputable def cohomologyCores (n : ℕ) :
    cohomology (Rep.res (U : Subgroup G).subtype A) n ⟶ cohomology A n :=
  inv (shapiroMap U (Rep.res (U : Subgroup G).subtype A) n) ≫
    cohomologyMap (coindTrace (U : Subgroup G) A) n

theorem cohomologyRes_comp_cohomologyCores (n : ℕ) :
    cohomologyRes A (U : Subgroup G) n ≫ cohomologyCores U A n = (U : Subgroup G).index • 𝟙 _ := by
  rw [cohomologyRes_eq_coindUnit_shapiroMap, cohomologyCores, Category.assoc, IsIso.hom_inv_id_assoc,
    ← cohomologyMap_comp, coindUnit_comp_coindTrace, cohomologyMap_nsmul, cohomologyMap_id]

end Corestriction

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cohomologyRes_comp_cohomologyCores
