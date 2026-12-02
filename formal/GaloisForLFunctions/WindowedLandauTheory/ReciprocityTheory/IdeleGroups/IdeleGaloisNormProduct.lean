import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalGaloisNormProduct
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleClassNorm

/-! After scalar extension, the idelic norm is the product of the
Galois conjugates. The same identity descends to idele classes. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain GroundTheory.ProfCoh IdeleGroup
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem IdeleGroup.extension_ideleNorm_eq_prod_smul (x : IdeleGroup L) :
    IdeleGroup.extension K L (ideleNorm x) = ∏ σ : Gal(L/K), σ • x := by
  apply ext_of_localUnits
  · intro w
    let v := w.under (𝓞 K)
    letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    let u : finitePlacesAbove L v := ⟨w, (mem_finitePlacesAbove L v w).mpr inferInstance⟩
    apply Units.ext
    rw [map_prod, Units.coe_prod]
    change AdicLiesOver.completionMap v w (finiteProj v (ideleNorm x) : v.adicCompletion K) =
      ∏ σ : Gal(L/K), (finiteProj w (σ • x) : w.adicCompletion L)
    rw [finiteProj_ideleNorm, coe_finiteLocalNorm]
    simp only [coe_finiteProj_smul]
    exact finiteCompletionMap_prod_local_norm v u (fun q => finiteProj q.val x)
  · intro w
    let v := w.comap (algebraMap K L)
    letI : w.1.LiesOver v.1 := ⟨rfl⟩
    let u : infinitePlacesAbove L v := ⟨w, (mem_infinitePlacesAbove L v w).mpr inferInstance⟩
    apply Units.ext
    rw [map_prod, Units.coe_prod]
    change algebraMap v.Completion w.Completion (infiniteProj v (ideleNorm x) : v.Completion) =
      ∏ σ : Gal(L/K), (infiniteProj w (σ • x) : w.Completion)
    rw [infiniteProj_ideleNorm, coe_infiniteLocalNorm]
    simp only [coe_infiniteProj_smul]
    exact infiniteCompletionMap_prod_local_norm v u (fun q => infiniteProj q.val x)

theorem IdeleClassGroup.extension_norm_eq_prod_smul (c : IdeleClassGroup L) :
    IdeleClassGroup.extension K L (ideleClassNorm K L c) = ∏ σ : Gal(L/K), σ • c := by
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective L c
  rw [ideleClassNorm_mk, IdeleClassGroup.extension_mk,
    IdeleGroup.extension_ideleNorm_eq_prod_smul, map_prod]
  exact Finset.prod_congr rfl (fun σ _ => (ideleClass_smul_mk K L σ x).symm)

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.IdeleGroup.extension_ideleNorm_eq_prod_smul
#print axioms GlobalTheory.Reciprocity.IdeleClassGroup.extension_norm_eq_prod_smul
