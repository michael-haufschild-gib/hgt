import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisTowerInflationInjective
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCohomologyTransitions
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitRepresentatives

/-! Finite relative Brauer classes inject into continuous cohomology with separable-closure units. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits groupCohomology IntermediateField

universe u

section Profinite

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

omit [IsGalois K L] in

theorem fixedField_le_of_le {U V : OpenNormalSubgroup Gal(L/K)} (h : V ≤ U) :
    fixedField (U : Subgroup Gal(L/K)) ≤ fixedField (V : Subgroup Gal(L/K)) :=
  fun _ hx => (mem_fixedField_iff _ _).2 fun σ hσ => (mem_fixedField_iff _ _).1 hx σ (h hσ)

theorem transition_comp_groupCohomologyQuotientGalUnitsIso {U V : OpenNormalSubgroup Gal(L/K)}
    (h : V ≤ U) (n : ℕ) :
    transition (galUnits.{u} K L) h n ≫ (groupCohomologyQuotientGalUnitsIso V n).hom =
      (groupCohomologyQuotientGalUnitsIso U n).hom ≫
        unitsInflationOfLE (fixedField_le_of_le h) n := by
  rw [groupCohomologyQuotientGalUnitsIso, groupCohomologyQuotientGalUnitsIso,
    groupCohomology.mapIso_hom, groupCohomology.mapIso_hom]
  unfold transition unitsInflationOfLE
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext1 σ
    obtain ⟨q, rfl⟩ := (quotientEquivGal V).surjective σ
    induction q using QuotientGroup.induction_on with
    | H g =>
      change quotientMapOfLE h ((quotientEquivGal V).symm
          (quotientEquivGal V (g : Gal(L/K) ⧸ (V : Subgroup Gal(L/K))))) =
        (quotientEquivGal U).symm (galRestrictOfLE (fixedField_le_of_le h)
          (quotientEquivGal V (g : Gal(L/K) ⧸ (V : Subgroup Gal(L/K)))))
      rw [MulEquiv.symm_apply_apply, quotientMapOfLE_mk, eq_comm, MulEquiv.symm_apply_eq,
        quotientEquivGal_mk_eq_restrictNormalHom,
        quotientEquivGal_mk_eq_restrictNormalHom, galRestrictOfLE_restrictNormalHom]
  · exact LinearMap.ext fun x => Additive.toMul.injective (Units.ext rfl)

theorem unitsInflation_fixedField_two_injective (U : OpenNormalSubgroup Gal(L/K)) :
    Function.Injective (unitsInflation (fixedField (U : Subgroup Gal(L/K))) 2).hom := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨y₀, rfl⟩ : ∃ y₀, (groupCohomologyQuotientGalUnitsIso U 2).hom.hom y₀ = y :=
    ⟨(groupCohomologyQuotientGalUnitsIso U 2).inv.hom y, by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
        LinearMap.id_apply]⟩
  have hinf : (inflation (galUnits.{u} K L) U 2).hom y₀ = 0 := by
    rw [inflation_galUnits_eq, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact hy
  obtain ⟨V, hVU, hV⟩ := exists_transition_eq_zero (galUnits.{u} K L) 2 U y₀ hinf
  have hsq := congrArg (fun φ => φ.hom y₀)
    (transition_comp_groupCohomologyQuotientGalUnitsIso hVU 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hV, map_zero] at hsq
  exact unitsInflationOfLE_two_injective (fixedField_le_of_le hVU)
    (hsq.symm.trans (map_zero _).symm)

theorem unitsInflation_two_injective_of_eq {E F : IntermediateField K L} [FiniteDimensional K E]
    [Normal K E] [FiniteDimensional K F] [Normal K F] (hEF : E = F)
    (hE : Function.Injective (unitsInflation E 2).hom) :
    Function.Injective (unitsInflation F 2).hom := by
  subst hEF
  exact hE

theorem brauerInflation_injective (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] : Function.Injective (brauerInflation E).hom := by
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  have : IsGalois K E := ⟨⟩
  let E' : FiniteGaloisIntermediateField K L := { toIntermediateField := E }
  exact unitsInflation_two_injective_of_eq
    (congrArg FiniteGaloisIntermediateField.toIntermediateField
      (fixedFiniteGalois_fixingOpenNormalSubgroup E'))
    (unitsInflation_fixedField_two_injective (fixingOpenNormalSubgroup E'))

end Profinite

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerInflation_injective
