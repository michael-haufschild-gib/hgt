import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalIdeleActions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicProductNorm
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.AlgebraNormContinuity

/-! Weak approximation transfers the field norm identity to every product
of completions over one place. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped Valued NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem finiteCompletionMap_prod_local_norm (v : HeightOneSpectrum (𝓞 K))
    (u : finitePlacesAbove L v) (x : FiniteCompletionsAbove L v) :
    AdicLiesOver.completionMap v u.val
        (∏ w : finitePlacesAbove L v, Algebra.norm (v.adicCompletion K) (x w)) =
      ∏ σ : Gal(L/K), finiteConjugateMap σ u.val (x (finiteConjugatePlace v σ u)) := by
  have hleft : Continuous fun x : FiniteCompletionsAbove L v =>
      AdicLiesOver.completionMap v u.val
        (∏ w : finitePlacesAbove L v, Algebra.norm (v.adicCompletion K) (x w)) :=
    (AdicLiesOver.continuous_completionMap v u.val).comp
      (continuous_finsetProd _ fun w _ =>
        (continuous_algebraNorm (v.adicCompletion K) (w.val.adicCompletion L)).comp
          (continuous_apply w))
  have hright : Continuous fun x : FiniteCompletionsAbove L v =>
      ∏ σ : Gal(L/K), finiteConjugateMap σ u.val (x (finiteConjugatePlace v σ u)) :=
    continuous_finsetProd _ fun σ _ => (continuous_finiteConjugateMap σ u.val).comp
      (continuous_apply (finiteConjugatePlace v σ u))
  apply congrFun ((denseRange_algebraMap_finiteCompletionsAbove L v).equalizer hleft hright ?_) x
  funext a
  simp only [Function.comp_apply, Pi.algebraMap_apply, finiteConjugateMap_algebraMap]
  rw [← algebraMap_norm_eq_prod_finiteCompletion_norms,
    AdicLiesOver.completionMap_algebraMap, Algebra.norm_eq_prod_automorphisms, map_prod]

theorem infiniteCompletionMap_prod_local_norm (v : InfinitePlace K)
    (u : infinitePlacesAbove L v) (x : InfiniteCompletionsAbove L v) :
    algebraMap v.Completion u.val.Completion
        (∏ w : infinitePlacesAbove L v, Algebra.norm v.Completion (x w)) =
      ∏ σ : Gal(L/K), infiniteConjugateMap σ u.val (x (infiniteConjugatePlace v σ u)) := by
  letI : NontriviallyNormedField v.Completion :=
    { non_trivial := by
        refine ⟨2, ?_⟩
        have h := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
          (map_zero _) (2 : v.Completion)
        rw [← h, map_ofNat]
        norm_num }
  letI (w : infinitePlacesAbove L v) : IsScalarTower K L w.val.Completion :=
    .of_algebraMap_eq fun _ => rfl
  have hd : DenseRange (algebraMap L (InfiniteCompletionsAbove L v)) :=
    Prod.snd_surjective.denseRange.comp
      (denseRange_algebraMap_prod_pi (K := L) (∅ : Finset (HeightOneSpectrum (𝓞 L)))
        (infinitePlacesAbove L v)) continuous_snd
  have hleft : Continuous fun x : InfiniteCompletionsAbove L v =>
      algebraMap v.Completion u.val.Completion
        (∏ w : infinitePlacesAbove L v, Algebra.norm v.Completion (x w)) :=
    (NumberField.LiesOver.continuous_completionMap (v := v) (w := u.val)).comp
      (continuous_finsetProd _ fun w _ =>
        (continuous_algebraNorm v.Completion w.val.Completion).comp (continuous_apply w))
  have hright : Continuous fun x : InfiniteCompletionsAbove L v =>
      ∏ σ : Gal(L/K), infiniteConjugateMap σ u.val (x (infiniteConjugatePlace v σ u)) :=
    continuous_finsetProd _ fun σ _ => (continuous_infiniteConjugateMap σ u.val).comp
      (continuous_apply (infiniteConjugatePlace v σ u))
  apply congrFun (hd.equalizer hleft hright ?_) x
  funext a
  simp only [Function.comp_apply, Pi.algebraMap_apply, infiniteConjugateMap_algebraMap]
  rw [← algebraMap_norm_eq_prod_infiniteCompletion_norms,
    ← IsScalarTower.algebraMap_apply K v.Completion u.val.Completion,
    IsScalarTower.algebraMap_apply K L u.val.Completion, Algebra.norm_eq_prod_automorphisms,
    map_prod]

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.finiteCompletionMap_prod_local_norm
#print axioms GlobalTheory.Reciprocity.infiniteCompletionMap_prod_local_norm
