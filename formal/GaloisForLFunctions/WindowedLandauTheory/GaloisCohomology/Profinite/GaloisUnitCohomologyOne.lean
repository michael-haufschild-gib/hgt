import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitRepresentatives
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! Finite-quotient descent and finite Hilbert 90 give vanishing of continuous unit cohomology in degree one. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits groupCohomology IntermediateField

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem isZero_groupCohomology_one_galUnits (K E : Type u) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] : IsZero (groupCohomology (galUnits.{u} K E) 1) := by
  have hz : ∀ x : groupCohomology (galUnits.{u} K E) 1, x = 0 := fun x =>
    H1_induction_on x fun f => by
      rw [H1π_eq_zero_iff]
      have hf := (mem_cocycles₁_iff (A := galUnits.{u} K E) f).1 f.2
      obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
        (fun σ => Additive.toMul (α := Eˣ) (f σ)) fun g h =>
          congrArg (Additive.toMul (α := Eˣ)) (hf g h)
      exact ⟨Additive.ofMul β, funext fun σ => congrArg (Additive.ofMul (α := Eˣ)) (hβ σ)⟩
  have : Subsingleton (groupCohomology (galUnits.{u} K E) 1) := ⟨fun a b => by rw [hz a, hz b]⟩
  exact ModuleCat.isZero_of_subsingleton _

variable [IsGalois K L]

theorem isZero_groupCohomology_one_quotientToInvariants_galUnits
    (U : OpenNormalSubgroup Gal(L/K)) :
    IsZero (groupCohomology ((galUnits.{u} K L).quotientToInvariants (U : Subgroup Gal(L/K))) 1) :=
  (isZero_groupCohomology_one_galUnits K (fixedField (U : Subgroup Gal(L/K)))).of_iso
    (groupCohomologyQuotientGalUnitsIso U 1)

theorem isZero_cohomology_one_galUnits : IsZero (cohomology (galUnits.{u} K L) 1) := by
  have hz (x : cohomology (galUnits.{u} K L) 1) : x = 0 := by
    obtain ⟨U, y, rfl⟩ := exists_inflation_eq (galUnits.{u} K L) 1 x
    letI := ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_one_quotientToInvariants_galUnits U)
    rw [Subsingleton.elim y 0, map_zero]
  letI : Subsingleton (cohomology (galUnits.{u} K L) 1) :=
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem subsingleton_cohomology_one_galUnits : Subsingleton (cohomology (galUnits.{u} K L) 1) :=
  ModuleCat.subsingleton_of_isZero isZero_cohomology_one_galUnits

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.subsingleton_cohomology_one_galUnits
