import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleClassCohomologyLimit
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteIdeleClassCohomology

/-! Finite-level Hilbert 90 gives vanishing of the first continuous
cohomology of the idele-class direct limit. -/

namespace GroundTheory.ProfCoh

open CategoryTheory CategoryTheory.Limits GroundTheory.Global FiniteSubfield

theorem isZero_cohomology_one_classLimitRep (K : FiniteSubfield) :
    IsZero (cohomology (classLimitRep K) 1) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have hz (x : cohomology (classLimitRep K) 1) : x = 0 := by
    obtain ⟨p, y, rfl⟩ := exists_classLevelInfl_eq 1 x
    letI : DiscreteTopology (p.1.1 ≃ₐ[K.1] p.1.1) :=
      krullTopology_discreteTopology_of_finiteDimensional K.1 p.1.1
    have h0 : IsZero (cohomology (ideleClassRep K.1 p.1.1) 1) :=
      isZero_groupCohomology_one_ideleClassRep.of_iso (cohomologyIsoGroupCohomology _ 1)
    rw [ModuleCat.isZero_iff_subsingleton] at h0
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isZero_cohomology_one_classLimitRep
