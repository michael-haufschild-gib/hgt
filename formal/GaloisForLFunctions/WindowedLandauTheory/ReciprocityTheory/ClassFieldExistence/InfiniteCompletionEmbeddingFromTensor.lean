import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.TensorProductFieldEmbedding
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionNormOfBaseChange

/-! An embedding over an infinite place extends to a unique completion
above it through the corresponding factor of the completed tensor product. -/

namespace GlobalTheory.Reciprocity

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [Algebra K L] [Algebra K M] (v : InfinitePlace K)
  [Algebra v.Completion M] [IsScalarTower K v.Completion M]

open scoped NumberField.LiesOver in
theorem existsUnique_infiniteCompletion_embedding_over (e : L →ₐ[K] M) :
    ∃! y : Σ w : infinitePlacesAbove L v, w.val.Completion →ₐ[v.Completion] M,
      ∀ x : L, y.2 (algebraMap L y.1.val.Completion x) = e x :=
  existsUnique_tensorFactorEmbedding (fun w : infinitePlacesAbove L v => w.val.Completion)
    (infiniteCompletionTensorEquiv L v)
    (fun a x w => congr_fun (infiniteCompletionTensorEquiv_tmul L v a x) w) e

end GlobalTheory.Reciprocity
