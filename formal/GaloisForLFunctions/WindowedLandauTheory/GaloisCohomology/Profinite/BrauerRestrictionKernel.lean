import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteInflationComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousInflationRestrictionHigher
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenGaloisSubgroupCohomology

/-! Hilbert 90 identifies the kernel of restriction in absolute degree two
with the relative degree-two classes of the finite field. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

local instance galoisOverIntermediate (E : IntermediateField K Ω) : IsGalois E Ω :=
  IsGalois.tower_top_of_isGalois K E Ω

theorem brauerRes_eq_res_comp_openCohomologyIso (U : OpenSubgroup Gal(Ω/K)) :
    brauerRes K (fixedField (U : Subgroup Gal(Ω/K))) Ω =
      cohomologyRes (galUnits.{0} K Ω) (U : Subgroup Gal(Ω/K)) 2 ≫ (openCohomologyIso U 2).hom := by
  rw [brauerRes_eq, openCohomologyIso_hom, cohomologyRes, ← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ (by ext σ x; rfl) (fun _ => rfl) 2

theorem exists_brauerInflation_of_brauerRes_eq_zero
    (U : OpenNormalSubgroup Gal(Ω/K)) (x : galoisBrauerGroup K Ω)
    (hx : (brauerRes K (fixedField (U : Subgroup Gal(Ω/K))) Ω).hom x = 0) :
    ∃ y : groupCohomology (galUnits.{0} K (fixedField (U : Subgroup Gal(Ω/K)))) 2,
      (brauerInflation (fixedField (U : Subgroup Gal(Ω/K)))).hom y = x := by
  let A := galUnits.{0} K Ω
  letI : IsDiscreteRep A := inferInstanceAs (IsDiscreteRep (galUnits.{0} K Ω))
  let N : Subgroup Gal(Ω/K) := U
  letI : N.Normal := inferInstanceAs ((U : Subgroup Gal(Ω/K)).Normal)
  letI : IsDiscreteRep (A.quotientToInvariants N) :=
    isDiscreteRep_quotientToInvariants_of_normal A N
  have h₁ : IsZero (cohomology (Rep.res N.subtype A) 1) :=
    isZero_cohomology_one_galUnits.of_iso (openCohomologyIso U.toOpenSubgroup 1)
  have hlow (i : ℕ) (hi : 0 < i) (h₂ : i < 2) : IsZero (cohomology (Rep.res N.subtype A) i) := by
    obtain rfl : i = 1 := by omega
    exact h₁
  have hr : (cohomologyRes A N 2).hom x = 0 := by
    apply (openCohomologyIso U.toOpenSubgroup 2).toLinearEquiv.injective
    rw [map_zero]
    change ((openCohomologyIso U.toOpenSubgroup 2).hom.hom)
      ((cohomologyRes A N 2).hom x) = 0
    rw [brauerRes_eq_res_comp_openCohomologyIso, ModuleCat.hom_comp, LinearMap.comp_apply] at hx
    exact hx
  have hx' : x ∈ LinearMap.ker (cohomologyRes A N 2).hom := hr
  rw [← range_cohomologyInfl_eq_ker_cohomologyRes U.toOpenSubgroup.isClosed two_ne_zero hlow] at hx'
  obtain ⟨z, hz⟩ := hx'
  rw [cohomologyInfl_eq_comparison_comp_inflation _ U, inflation_galUnits_eq] at hz
  exact ⟨(groupCohomologyQuotientGalUnitsIso U 2).hom.hom
    ((cohomologyToGroupCohomology (A.quotientToInvariants N) 2).hom z), hz⟩

theorem exists_brauerInflation_of_finite_brauerRes_eq_zero
    (E : FiniteGaloisIntermediateField K Ω) (x : galoisBrauerGroup K Ω)
    (hx : (brauerRes K E.toIntermediateField Ω).hom x = 0) :
    ∃ y : groupCohomology (galUnits.{0} K E.toIntermediateField) 2,
      (brauerInflation E.toIntermediateField).hom y = x := by
  obtain ⟨U, rfl⟩ : ∃ U : OpenNormalSubgroup Gal(Ω/K), fixedFiniteGalois U = E :=
    ⟨fixingOpenNormalSubgroup E, fixedFiniteGalois_fixingOpenNormalSubgroup E⟩
  exact exists_brauerInflation_of_brauerRes_eq_zero U x hx

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_brauerInflation_of_brauerRes_eq_zero
#print axioms GroundTheory.ProfCoh.exists_brauerInflation_of_finite_brauerRes_eq_zero
