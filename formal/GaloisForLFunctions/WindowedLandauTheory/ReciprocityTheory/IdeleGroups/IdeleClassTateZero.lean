import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.FixedIdeleClassDescent
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleGaloisNormProduct
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.AbelianIdeleClassNormIndex
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.MultiplicativeTateNorm

/-! The degree-zero Tate group of idele classes is the norm quotient
of the base idele class group. Finite Artin reciprocity computes its order. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField GroundTheory.ProfCoh GroundTheory.LocalField

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

def ideleClassesToTateZero : IdeleClassGroup K →* TateZero Gal(L/K) (IdeleClassGroup L) :=
  (QuotientGroup.mk' _).comp
    ((IdeleClassGroup.extension K L).codRestrict (invariants Gal(L/K) (IdeleClassGroup L))
      fun c => (mem_invariants _ _).mpr fun σ => ideleClass_smul_extension K L σ c)

theorem ideleClassesToTateZero_surjective : Function.Surjective (ideleClassesToTateZero K L) := by
  intro q
  obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
  obtain ⟨a, ha⟩ := exists_ideleClass_extension_of_fixed c ((mem_invariants _ _).mp hc)
  exact ⟨a, congrArg (QuotientGroup.mk' _) (Subtype.ext ha)⟩

theorem ker_ideleClassesToTateZero : (ideleClassesToTateZero K L).ker = (ideleClassNorm K L).range := by
  ext c
  rw [MonoidHom.mem_ker, ideleClassesToTateZero, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, MonoidHom.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, IdeleClassGroup.extension_injective (K := K) (L := L) ?_⟩
    exact (IdeleClassGroup.extension_norm_eq_prod_smul (K := K) (L := L) x).trans
      ((tateNorm_apply Gal(L/K) (IdeleClassGroup L) x).symm.trans hx)
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [tateNorm_apply]
    exact (IdeleClassGroup.extension_norm_eq_prod_smul (K := K) (L := L) x).symm

theorem natCard_ideleClassTateZero [IsAbelianGalois K L] :
    Nat.card (TateZero Gal(L/K) (IdeleClassGroup L)) = Module.finrank K L := by
  let e := QuotientGroup.quotientKerEquivOfSurjective
    (ideleClassesToTateZero K L) (ideleClassesToTateZero_surjective K L)
  rw [← Nat.card_congr e.toEquiv]
  change (ideleClassesToTateZero K L).ker.index = _
  rw [ker_ideleClassesToTateZero]
  exact index_range_ideleClassNorm_eq_degree K L

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.natCard_ideleClassTateZero
