import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCorestriction
import Mathlib.Data.ZMod.Basic

/-! Restriction to an open subgroup of prime-to-(p) index is injective
on cohomology with characteristic-(p) coefficients. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

theorem cohomologyRes_injective_of_prime_not_dvd_index (U : OpenSubgroup G)
    (hU : ¬ p ∣ (U : Subgroup G).index) (A : Rep.{0} (ZMod p) G) [IsDiscreteRep A] (n : ℕ) :
    Function.Injective (cohomologyRes A (U : Subgroup G) n).hom := by
  let i := (U : Subgroup G).index
  let r := (cohomologyRes A (U : Subgroup G) n).hom
  let c := (cohomologyCores U A n).hom
  have hscale (x : cohomology A n) : c (r x) = i • x := by
    have h := congrArg (fun f : cohomology A n ⟶ cohomology A n => f.hom x)
      (cohomologyRes_comp_cohomologyCores U A n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul,
      ModuleCat.hom_id] at h
    exact h
  have hi : (i : ZMod p) ≠ 0 := fun h => hU ((ZMod.natCast_eq_zero_iff i p).1 h)
  intro x y h
  apply smul_right_injective (cohomology A n) hi
  simp only [Nat.cast_smul_eq_nsmul]
  exact (hscale x).symm.trans ((congrArg c h).trans (hscale y))

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cohomologyRes_injective_of_prime_not_dvd_index
