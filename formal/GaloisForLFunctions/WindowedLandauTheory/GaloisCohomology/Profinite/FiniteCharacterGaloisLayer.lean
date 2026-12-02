import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteNormalIdeleLevels

/-! The fixed field of a finite character kernel, after adjoining a number field,
has Galois group identified with the image of the character over that field. -/

noncomputable section

open IntermediateField

namespace GroundTheory.Global.FiniteSubfield

local notation "ℚ̄" => AlgebraicClosure ℚ
local notation "Γ" => ℚ̄ ≃ₐ[ℚ] ℚ̄

variable {G : Type*} [Group G] (K : FiniteSubfield) (χ : Γ →* G)
  (hχ : IsOpen (χ.ker : Set Γ))

/-- The extension detected by the character on automorphisms fixing the base field. -/
def characterLayer : FiniteSubfield :=
  ofOpenSubgroup ⟨K.1.fixingSubgroup ⊓ χ.ker, K.1.fixingSubgroup_isOpen.inter hχ⟩

theorem fixingSubgroup_characterLayer :
    (characterLayer K χ hχ).1.fixingSubgroup = K.1.fixingSubgroup ⊓ χ.ker :=
  fixingSubgroup_ofOpenSubgroup _

theorem le_characterLayer : K ≤ characterLayer K χ hχ := by
  change K.1 ≤ (characterLayer K χ hχ).1
  rw [← InfiniteGalois.fixedField_fixingSubgroup K.1,
    ← InfiniteGalois.fixedField_fixingSubgroup (characterLayer K χ hχ).1,
    fixingSubgroup_characterLayer]
  exact IntermediateField.fixedField_le inf_le_left

instance : Fact (K ≤ characterLayer K χ hχ) := ⟨le_characterLayer K χ hχ⟩

theorem subgroupOf_fixingSubgroup_characterLayer :
    ((characterLayer K χ hχ).1.fixingSubgroup.subgroupOf K.1.fixingSubgroup) =
      (χ.comp K.1.fixingSubgroup.subtype).ker := by
  rw [fixingSubgroup_characterLayer]
  ext g
  exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩

instance : ((characterLayer K χ hχ).1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal := by
  rw [subgroupOf_fixingSubgroup_characterLayer]
  infer_instance

instance : IsGalois K.1 (characterLayer K χ hχ).1 := isGalois_of_normal

theorem ker_restrictHom_characterLayer :
    (restrictHom (F := K) (E := characterLayer K χ hχ)).ker =
      (χ.comp K.1.fixingSubgroup.subtype).ker := by
  rw [ker_restrictHom, subgroupOf_fixingSubgroup_characterLayer]

/-- Restriction to the fixed field realizes exactly the image of the character. -/
def characterLayerGalEquiv :
    ((characterLayer K χ hχ).1 ≃ₐ[K.1] (characterLayer K χ hχ).1) ≃*
      (χ.comp K.1.fixingSubgroup.subtype).range := by
  let r := restrictHom (F := K) (E := characterLayer K χ hχ)
  let f := χ.comp K.1.fixingSubgroup.subtype
  have hk : r.ker = f.ker := ker_restrictHom_characterLayer K χ hχ
  exact (QuotientGroup.quotientKerEquivOfSurjective r restrictHom_surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivRange f))

theorem characterLayerGalEquiv_restrict (g : K.1.fixingSubgroup) :
    (characterLayerGalEquiv K χ hχ (restrictHom (E := characterLayer K χ hχ) g) : G) = χ g := by
  let r := restrictHom (F := K) (E := characterLayer K χ hχ)
  have hr : (QuotientGroup.quotientKerEquivOfSurjective r restrictHom_surjective).symm (r g) =
      (g : K.1.fixingSubgroup ⧸ r.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  let f := χ.comp K.1.fixingSubgroup.subtype
  have hk : r.ker = f.ker := ker_restrictHom_characterLayer K χ hχ
  change ((QuotientGroup.quotientKerEquivRange f
    (QuotientGroup.quotientMulEquivOfEq hk
      ((QuotientGroup.quotientKerEquivOfSurjective r restrictHom_surjective).symm (r g)))) : G) = χ g
  rw [hr, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

instance [IsCyclic G] : IsCyclic ((characterLayer K χ hχ).1 ≃ₐ[K.1] (characterLayer K χ hχ).1) :=
  isCyclic_of_injective
    ((χ.comp K.1.fixingSubgroup.subtype).range.subtype.comp (characterLayerGalEquiv K χ hχ).toMonoidHom)
    (Subtype.val_injective.comp (characterLayerGalEquiv K χ hχ).injective)

theorem characterLayer_le_fixedField {H : Subgroup Γ} (hH : H ≤ χ.ker) :
    (characterLayer K χ hχ).1 ≤ fixedField (K.1.fixingSubgroup ⊓ H) :=
  IntermediateField.fixedField_le (inf_le_inf_left _ hH)

end GroundTheory.Global.FiniteSubfield

#print axioms GroundTheory.Global.FiniteSubfield.characterLayerGalEquiv_restrict
#print axioms GroundTheory.Global.FiniteSubfield.characterLayer_le_fixedField
