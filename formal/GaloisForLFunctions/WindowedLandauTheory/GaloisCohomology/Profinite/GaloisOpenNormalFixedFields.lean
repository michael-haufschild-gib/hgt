import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenNormal
import Mathlib.FieldTheory.Galois.Infinite

/-! Open normal subgroups of an infinite Galois group correspond to finite Galois subextensions. -/

namespace GroundTheory.ProfCoh

open IntermediateField InfiniteGalois

universe u

variable {K : Type*} {L : Type u} [Field K] [Field L] [Algebra K L]

section FixingSubgroup

theorem isOpen_fixingSubgroup_finiteGalois (E : FiniteGaloisIntermediateField K L) :
    IsOpen (E.fixingSubgroup : Set Gal(L/K)) :=
  fixingSubgroup_isOpen E.toIntermediateField

theorem normal_fixingSubgroup_finiteGalois [IsGalois K L] (E : FiniteGaloisIntermediateField K L) :
    E.fixingSubgroup.Normal :=
  (normal_iff_isGalois E.toIntermediateField).2 E.isGalois

variable [IsGalois K L]

def fixingOpenNormalSubgroup (E : FiniteGaloisIntermediateField K L) :
    OpenNormalSubgroup Gal(L/K) where
  toSubgroup := E.fixingSubgroup
  isOpen' := isOpen_fixingSubgroup_finiteGalois E
  isNormal' := normal_fixingSubgroup_finiteGalois E

@[simp]
theorem coe_fixingOpenNormalSubgroup
    (E : FiniteGaloisIntermediateField K L) :
    (fixingOpenNormalSubgroup E : Subgroup Gal(L/K)) = E.fixingSubgroup :=
  rfl

end FixingSubgroup

section FixedField

variable [IsGalois K L] (U : OpenNormalSubgroup Gal(L/K))

def openNormalToClosed : ClosedSubgroup Gal(L/K) :=
  ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩

instance : (openNormalToClosed U).Normal :=
  U.isNormal'

@[simp]
theorem fixingSubgroup_fixedField_openNormalSubgroup :
    (fixedField (U : Subgroup Gal(L/K))).fixingSubgroup = U :=
  fixingSubgroup_fixedField (openNormalToClosed U)

instance finiteDimensional_fixedField_openNormalSubgroup :
    FiniteDimensional K (fixedField (U : Subgroup Gal(L/K))) := by
  refine (isOpen_iff_finite _).1 ?_
  rw [fixingSubgroup_fixedField_openNormalSubgroup]
  exact U.isOpen

instance isGalois_fixedField_openNormalSubgroup :
    IsGalois K (fixedField (U : Subgroup Gal(L/K))) := by
  refine (normal_iff_isGalois _).1 ?_
  rw [fixingSubgroup_fixedField_openNormalSubgroup]
  exact U.isNormal'

noncomputable def fixedFiniteGalois : FiniteGaloisIntermediateField K L where
  toIntermediateField := fixedField (U : Subgroup Gal(L/K))

@[simp]
theorem fixedFiniteGalois_toIntermediateField :
    (fixedFiniteGalois U).toIntermediateField = fixedField (U : Subgroup Gal(L/K)) :=
  rfl

noncomputable def quotientEquivGal :
    Gal(L/K) ⧸ (U : Subgroup Gal(L/K)) ≃* Gal(fixedField (U : Subgroup Gal(L/K))/K) :=
  normalAutEquivQuotient (openNormalToClosed U)

@[simp]
theorem quotientEquivGal_mk_apply (σ : Gal(L/K)) (x : fixedField (U : Subgroup Gal(L/K))) :
    ((quotientEquivGal U (σ : Gal(L/K) ⧸ (U : Subgroup Gal(L/K))) x : _) : L) = σ x :=
  AlgEquiv.restrictNormal_commutes σ _ x

end FixedField

section Correspondence

variable [IsGalois K L]

@[simp]
theorem fixingOpenNormalSubgroup_fixedFiniteGalois
    (U : OpenNormalSubgroup Gal(L/K)) : fixingOpenNormalSubgroup (fixedFiniteGalois U) = U := by
  ext σ
  change σ ∈ (fixedField (U : Subgroup Gal(L/K))).fixingSubgroup ↔ σ ∈ (U : Subgroup Gal(L/K))
  rw [fixingSubgroup_fixedField_openNormalSubgroup]

@[simp]
theorem fixedFiniteGalois_fixingOpenNormalSubgroup
    (E : FiniteGaloisIntermediateField K L) : fixedFiniteGalois (fixingOpenNormalSubgroup E) = E :=
  FiniteGaloisIntermediateField.val_injective (fixedField_fixingSubgroup E.toIntermediateField)

noncomputable def openNormalSubgroupEquiv :
    OpenNormalSubgroup Gal(L/K) ≃o (FiniteGaloisIntermediateField K L)ᵒᵈ where
  toFun U := OrderDual.toDual (fixedFiniteGalois U)
  invFun E := fixingOpenNormalSubgroup (OrderDual.ofDual E)
  left_inv U := fixingOpenNormalSubgroup_fixedFiniteGalois U
  right_inv E := fixedFiniteGalois_fixingOpenNormalSubgroup (OrderDual.ofDual E)
  map_rel_iff' {U V} := by
    change fixedField (V : Subgroup Gal(L/K)) ≤ fixedField (U : Subgroup Gal(L/K)) ↔ U ≤ V
    rw [le_iff_le, fixingSubgroup_fixedField_openNormalSubgroup]
    exact Iff.rfl

@[simp]
theorem openNormalSubgroupEquiv_apply (U : OpenNormalSubgroup Gal(L/K)) :
    (OrderDual.ofDual (openNormalSubgroupEquiv U)).toIntermediateField =
      fixedField (U : Subgroup Gal(L/K)) :=
  rfl

@[simp]
theorem coe_openNormalSubgroupEquiv_symm_apply (E : FiniteGaloisIntermediateField K L) :
    ((openNormalSubgroupEquiv.symm (OrderDual.toDual E) : OpenNormalSubgroup Gal(L/K)) :
      Subgroup Gal(L/K)) = E.fixingSubgroup :=
  rfl

end Correspondence

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.openNormalSubgroupEquiv
