import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteProductFieldEmbedding

/-! If scalar extension splits into finitely many field factors, an
embedding over the ground field extends through exactly one factor. -/

namespace GlobalTheory.Reciprocity

open scoped TensorProduct

variable {K F L M J : Type*} [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra K L] [Algebra K M] [Algebra F M] [IsScalarTower K F M] [Fintype J]
  (A : J → Type*) [∀ j, Field (A j)] [∀ j, Algebra F (A j)] [∀ j, Algebra L (A j)]

theorem existsUnique_tensorFactorEmbedding (eqv : F ⊗[K] L ≃ₐ[F] (∀ j, A j))
    (ht : ∀ (a : F) (x : L) (j : J),
      eqv (a ⊗ₜ[K] x) j = algebraMap F (A j) a * algebraMap L (A j) x)
    (e : L →ₐ[K] M) :
    ∃! y : Σ j, A j →ₐ[F] M, ∀ x : L, y.2 (algebraMap L (A y.1) x) = e x := by
  classical
  let τ : (∀ j, A j) →ₐ[F] M :=
    (Algebra.TensorProduct.lift (Algebra.ofId F M) e (fun _ _ => Commute.all _ _)).comp
      eqv.symm.toAlgHom
  have hτ (a : F) (x : L) : τ (eqv (a ⊗ₜ[K] x)) = algebraMap F M a * e x := by
    simp only [τ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
  obtain ⟨i, ⟨g, hg⟩, hi⟩ := exists_unique_algHom_factor_eval A τ
  refine ⟨⟨i, g⟩, fun x => ?_, ?_⟩
  · have h := DFunLike.congr_fun hg (eqv (1 ⊗ₜ[K] x))
    change g (eqv (1 ⊗ₜ[K] x) i) = τ (eqv (1 ⊗ₜ[K] x)) at h
    rw [ht, hτ] at h
    simpa only [map_one, one_mul] using h
  · rintro ⟨j, g'⟩ h'
    let f := g'.comp (Pi.evalAlgHom F A j)
    have hcomp : f.comp eqv.toAlgHom = τ.comp eqv.toAlgHom := by
      apply Algebra.TensorProduct.ext'
      intro a x
      change g' (eqv (a ⊗ₜ[K] x) j) = τ (eqv (a ⊗ₜ[K] x))
      rw [ht, hτ, map_mul, g'.commutes, h']
    have heq : f = τ := AlgHom.ext fun x => by
      obtain ⟨y, rfl⟩ := eqv.surjective x
      exact DFunLike.congr_fun hcomp y
    have hj : j = i := hi _ ⟨g', heq⟩
    subst j
    have hg' : g' = g := AlgHom.ext fun x => by
      let y : ∀ j, A j := Pi.single i x
      have h := DFunLike.congr_fun (heq.trans hg.symm) y
      change g' (y i) = g (y i) at h
      simpa only [y, Pi.single_eq_same] using h
    exact congrArg (Sigma.mk i) hg'

end GlobalTheory.Reciprocity
