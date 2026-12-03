import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ClassFormationDegreeThreeVanishing
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalKummerOpenCohomology

/-! The local class formation and the Kummer sequence give degree-three vanishing for roots of unity. -/

namespace GroundTheory.ProfCoh

variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem subsingleton_cohomology_three_galUnits_open (U : OpenSubgroup Gal(Ω/K)) :
    Subsingleton (cohomology (Rep.res (U : Subgroup Gal(Ω/K)).subtype (galUnits.{0} K Ω)) 3) :=
  (localClassFormationOfIsSepClosure K Ω).subsingleton_cohomology_three U

theorem subsingleton_cohomology_three_rootsOfUnity {n : ℕ} (hn : (n : K) ≠ 0)
    (U : OpenSubgroup Gal(Ω/K)) :
    Subsingleton (cohomology (Rep.res (U : Subgroup Gal(Ω/K)).subtype (galRootsOfUnity.{0} K Ω n)) 3) :=
  subsingleton_cohomology_three_rootsOfUnity_open K Ω hn U
    (subsingleton_cohomology_three_galUnits_open K Ω U)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.subsingleton_cohomology_three_galUnits_open
#print axioms GroundTheory.ProfCoh.subsingleton_cohomology_three_rootsOfUnity
