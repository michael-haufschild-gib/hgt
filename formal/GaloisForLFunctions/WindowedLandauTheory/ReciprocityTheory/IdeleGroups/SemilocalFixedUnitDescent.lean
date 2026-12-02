import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalDecompositionActions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FixedLocalUnitsDescent

/-! A Galois-fixed tuple over a place descends to a unit of the base
completion. One coordinate descends by the local fixed-field theorem
and transitivity determines the other coordinates. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem exists_finiteUnit_of_fixed (v : HeightOneSpectrum (𝓞 K)) (x : FiniteUnitsAbove L v)
    (hx : ∀ σ : Gal(L/K), σ • x = x) :
    ∃ a : (v.adicCompletion K)ˣ, ∀ u : finitePlacesAbove L v,
      Units.map (AdicLiesOver.completionMap v u.val) a = x u := by
  obtain ⟨w⟩ := nonempty_finitePlacesAbove (L := L) v
  obtain ⟨a, ha⟩ := exists_localUnit_of_fixed_decomposition v w.val (x w) (fun δ => by
    rw [← coe_finiteUnitsAbove_stabilizer v w δ, hx δ.val])
  let y : FiniteUnitsAbove L v := fun u => Units.map (AdicLiesOver.completionMap v u.val) a
  have hy (σ : Gal(L/K)) : σ • y = y := by
    funext u
    apply Units.ext
    rw [coe_finiteUnitsAbove_smul]
    exact finiteConjugateMap_base v σ u a
  have hw : y w = x w := ha
  refine ⟨a, fun u => ?_⟩
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq Gal(L/K) w u
  have hplace : finiteConjugatePlace v σ (σ • w) = w := by
    simpa only [inv_inv] using (show finiteConjugatePlace v (σ⁻¹)⁻¹ (σ • w) = w
      from inv_smul_smul σ w)
  have he : y (finiteConjugatePlace v σ (σ • w)) = x (finiteConjugatePlace v σ (σ • w)) :=
    hplace.symm ▸ hw
  change y (σ • w) = x (σ • w)
  have h := coe_finiteUnitsAbove_smul v σ y (σ • w)
  rw [hy σ, he, ← coe_finiteUnitsAbove_smul v σ x (σ • w), hx σ] at h
  exact Units.ext h

theorem exists_infiniteUnit_of_fixed (v : InfinitePlace K) (x : InfiniteUnitsAbove L v)
    (hx : ∀ σ : Gal(L/K), σ • x = x) :
    ∃ a : v.Completionˣ, ∀ u : infinitePlacesAbove L v,
      Units.map (algebraMap v.Completion u.val.Completion) a = x u := by
  obtain ⟨w⟩ := nonempty_infinitePlacesAbove (L := L) v
  letI : IsGalois v.Completion w.val.Completion := isGalois_infiniteCompletion v w.val
  obtain ⟨a, ha⟩ := exists_unit_of_galois_fixed (F := v.Completion) (x w) (fun σ => by
    obtain ⟨δ, rfl⟩ := (infiniteDecompositionMulEquiv v w.val).surjective σ
    rw [← coe_infiniteUnitsAbove_stabilizer v w δ, hx δ.val])
  let y : InfiniteUnitsAbove L v := fun u => Units.map (algebraMap v.Completion u.val.Completion) a
  have hy (σ : Gal(L/K)) : σ • y = y := by
    funext u
    apply Units.ext
    rw [coe_infiniteUnitsAbove_smul]
    exact infiniteConjugateMap_base v σ u a
  have hw : y w = x w := ha
  refine ⟨a, fun u => ?_⟩
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq Gal(L/K) w u
  have hplace : infiniteConjugatePlace v σ (σ • w) = w := by
    simpa only [inv_inv] using (show infiniteConjugatePlace v (σ⁻¹)⁻¹ (σ • w) = w
      from inv_smul_smul σ w)
  have he : y (infiniteConjugatePlace v σ (σ • w)) = x (infiniteConjugatePlace v σ (σ • w)) :=
    hplace.symm ▸ hw
  change y (σ • w) = x (σ • w)
  have h := coe_infiniteUnitsAbove_smul v σ y (σ • w)
  rw [hy σ, he, ← coe_infiniteUnitsAbove_smul v σ x (σ • w), hx σ] at h
  exact Units.ext h

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_finiteUnit_of_fixed
#print axioms GlobalTheory.Reciprocity.exists_infiniteUnit_of_fixed
