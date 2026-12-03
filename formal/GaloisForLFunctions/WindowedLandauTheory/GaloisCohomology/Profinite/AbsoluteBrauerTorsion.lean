import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitRepresentatives
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCohomologyRestrictionIndex

/-! Each absolute Brauer class is killed by the order of a finite Galois
group from which it inflates. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.GroupCoh

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem exists_nsmul_eq_zero_brauerGroup (x : galoisBrauerGroup K L) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨E, z, rfl⟩ := exists_brauerInflation_eq x
  refine ⟨Nat.card Gal(E.toIntermediateField/K), Nat.card_pos.ne', ?_⟩
  have h := congrArg (brauerInflation E.toIntermediateField).hom
    (card_smul_groupCohomology_succ (galUnits.{0} K E.toIntermediateField) 1 z)
  simpa only [map_nsmul, map_zero] using h

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_nsmul_eq_zero_brauerGroup
