import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteProductFieldEmbedding
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionTensorEquivalence

/-! A field embedding over a finite place extends to one completion
above that place, by selecting a factor of the completed tensor product. -/

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped TensorProduct GlobalTheory.Reciprocity.AdicLiesOver

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [Algebra K L] [Algebra K M] (v : HeightOneSpectrum (𝓞 K))
  [Algebra (v.adicCompletion K) M] [IsScalarTower K (v.adicCompletion K) M]

theorem existsUnique_completion_embedding_over (e : L →ₐ[K] M) :
    ∃! y : Σ w : finitePlacesAbove L v, w.val.adicCompletion L →ₐ[v.adicCompletion K] M,
      ∀ x : L, y.2 (algebraMap L (y.1.val.adicCompletion L) x) = e x := by
  classical
  let F := v.adicCompletion K
  let τ : FiniteCompletionsAbove L v →ₐ[F] M :=
    (Algebra.TensorProduct.lift (Algebra.ofId F M) e (fun _ _ => Commute.all _ _)).comp
      (finiteCompletionTensorEquiv L v).symm.toAlgHom
  have hτ (a : F) (x : L) :
      τ (finiteCompletionTensorEquiv L v (a ⊗ₜ[K] x)) = algebraMap F M a * e x := by
    simp only [τ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
  obtain ⟨w, ⟨g, hg⟩, hw⟩ := exists_unique_algHom_factor_eval
    (fun w : finitePlacesAbove L v => w.val.adicCompletion L) τ
  refine ⟨⟨w, g⟩, fun x => ?_, ?_⟩
  · have h := DFunLike.congr_fun hg (finiteCompletionTensorEquiv L v (1 ⊗ₜ[K] x))
    change g (finiteCompletionTensorEquiv L v (1 ⊗ₜ[K] x) w) =
      τ (finiteCompletionTensorEquiv L v (1 ⊗ₜ[K] x)) at h
    rw [show finiteCompletionTensorEquiv L v (1 ⊗ₜ[K] x) w =
      algebraMap L (w.val.adicCompletion L) x from
        congr_fun (finiteCompletionTensorEquiv_one_tmul L v x) w, hτ, map_one, one_mul] at h
    exact h
  · rintro ⟨w', g'⟩ h'
    let f := g'.comp (Pi.evalAlgHom F (fun v' : finitePlacesAbove L v => v'.val.adicCompletion L) w')
    have hcomp : f.comp (finiteCompletionTensorEquiv L v).toAlgHom =
        τ.comp (finiteCompletionTensorEquiv L v).toAlgHom := by
      apply Algebra.TensorProduct.ext'
      intro a x
      change g' (finiteCompletionTensorMap L v (a ⊗ₜ[K] x) w') =
        τ (finiteCompletionTensorEquiv L v (a ⊗ₜ[K] x))
      rw [finiteCompletionTensorMap_tmul, hτ]
      change g' (algebraMap F _ a * algebraMap L _ x) = algebraMap F M a * e x
      rw [map_mul, g'.commutes, h']
    have hEq : f = τ := AlgHom.ext fun x => by
      obtain ⟨y, rfl⟩ := (finiteCompletionTensorEquiv L v).surjective x
      exact DFunLike.congr_fun hcomp y
    have hw' : w' = w := hw _ ⟨g', hEq⟩
    subst w'
    have heg : g' = g := AlgHom.ext fun x => by
      let y : FiniteCompletionsAbove L v := Pi.single w x
      have h := DFunLike.congr_fun (hEq.trans hg.symm) y
      change g' (y w) = g (y w) at h
      simpa only [y, Pi.single_eq_same] using h
    exact congrArg (Sigma.mk w) heg

theorem exists_completion_embedding_over (e : L →ₐ[K] M) :
    ∃ (w : finitePlacesAbove L v) (g : w.val.adicCompletion L →ₐ[v.adicCompletion K] M),
      ∀ x : L, g (algebraMap L (w.val.adicCompletion L) x) = e x := by
  obtain ⟨⟨w, g⟩, hg⟩ := (existsUnique_completion_embedding_over v e).exists
  exact ⟨w, g, hg⟩

end GlobalTheory.Reciprocity
