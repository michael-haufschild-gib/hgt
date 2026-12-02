import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousUnitScalarTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AbsoluteIdeleCoefficientSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyGroupEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisCohomologyBaseRestriction

/-! Restriction of scalars identifies the absolute Galois group of a
finite subfield with its fixing subgroup and preserves the unit action. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.Global IntermediateField

local notation "ℚ̄" => AlgebraicClosure ℚ

local instance (E : IntermediateField ℚ ℚ̄) : IsGalois E ℚ̄ :=
  IsGalois.tower_top_of_isGalois ℚ E ℚ̄

noncomputable section

instance isDiscreteRep_unitsLimitRep (K : FiniteSubfield) : IsDiscreteRep (unitsLimitRep K) :=
  isDiscreteRep_res_subtype (galUnitsZ ℚ ℚ̄) K.1.fixingSubgroup

def numberFieldGalToFixing (K : FiniteSubfield) : Gal(ℚ̄/K.1) ≃* K.1.fixingSubgroup :=
  K.1.fixingSubgroupEquiv.symm

theorem continuous_numberFieldGalToFixing (K : FiniteSubfield) :
    Continuous (numberFieldGalToFixing K) :=
  (continuous_restrictScalarsHom_of_tower ℚ K.1 ℚ̄).subtype_mk _

theorem continuous_numberFieldGalToFixing_symm (K : FiniteSubfield) :
    Continuous (numberFieldGalToFixing K).symm :=
  (Continuous.homeoOfEquivCompactToT2 (f := (numberFieldGalToFixing K).toEquiv)
    (continuous_numberFieldGalToFixing K)).symm.continuous

def numberFieldUnitCoefficientMap (K : FiniteSubfield) :
    Rep.res (numberFieldGalToFixing K).toMonoidHom (unitsLimitRep K) ⟶ galUnitsZ K.1 ℚ̄ :=
  Rep.ofHom ⟨LinearMap.id, fun _ => LinearMap.ext fun _ => rfl⟩

abbrev numberFieldUnitCochainMap (K : FiniteSubfield) :
    cochainsComplex (unitsLimitRep K) ⟶ cochainsComplex (galUnitsZ K.1 ℚ̄) :=
  cochainsMapAlong (numberFieldGalToFixing K).toMonoidHom (continuous_numberFieldGalToFixing K)
    (numberFieldUnitCoefficientMap K)

def numberFieldUnitCohomologyZIso (K : FiniteSubfield) (n : ℕ) :
    cohomology (unitsLimitRep K) n ≅ cohomology (galUnitsZ K.1 ℚ̄) n := by
  have h : IsIso (HomologicalComplex.homologyMap (numberFieldUnitCochainMap K) n) :=
    isIso_cohomologyMapAlong_of_mulEquiv (numberFieldGalToFixing K)
      (continuous_numberFieldGalToFixing K) (continuous_numberFieldGalToFixing_symm K)
      (numberFieldUnitCoefficientMap K) Function.bijective_id n
  exact @asIso _ _ _ _ (HomologicalComplex.homologyMap (numberFieldUnitCochainMap K) n) h

def numberFieldUnitCohomologyAddEquiv (K : FiniteSubfield) (n : ℕ) :
    cohomology (unitsLimitRep K) n ≃+ cohomology (galUnits K.1 ℚ̄) n :=
  (numberFieldUnitCohomologyZIso K n).toLinearEquiv.toAddEquiv.trans
    (continuousUnitCohomologyScalarAddEquiv (galUnitsHom K.1 ℚ̄) n).symm


theorem numberFieldUnitCohomologyAddEquiv_scalar_apply (K : FiniteSubfield) (n : ℕ)
    (x : cohomology (unitsLimitRep K) n) :
    continuousUnitCohomologyScalarAddEquiv (galUnitsHom K.1 ℚ̄) n
      (numberFieldUnitCohomologyAddEquiv K n x) =
      (HomologicalComplex.homologyMap (numberFieldUnitCochainMap K) n).hom x := by
  exact AddEquiv.apply_symm_apply _ _

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.numberFieldUnitCohomologyAddEquiv
