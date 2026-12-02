import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalIdeleExtension

/-! Evaluating the extended semilocal units in the local field containing
the embedded levels gives the same result as evaluation before extension. -/

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K L M Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M] [Field Ω] [Algebra K L] [Algebra K M]
  [Algebra L M] [IsScalarTower K L M] [Algebra K Ω]

theorem finiteUnitsAboveExtension_completionEmbedding (v : HeightOneSpectrum (𝓞 K))
    [Algebra (v.adicCompletion K) Ω] [IsScalarTower K (v.adicCompletion K) Ω]
    (e : L →ₐ[K] Ω) (e' : M →ₐ[K] Ω)
    (he : ∀ x : L, e' (algebraMap L M x) = e x) (a : FiniteUnitsAbove L v) :
    let p := completionEmbeddingPair v e
    let q := completionEmbeddingPair v e'
    q.2 (finiteUnitsAboveExtension v a q.1) = p.2 (a p.1) := by
  exact congrArg (fun b : Σ w : finitePlacesAbove L v,
    w.val.adicCompletion L →ₐ[v.adicCompletion K] Ω => b.2 (a b.1))
    (completionEmbeddingPair_transition_eq v e e' he)

theorem infiniteUnitsAboveExtension_completionEmbedding (v : InfinitePlace K)
    [Algebra v.Completion Ω] [IsScalarTower K v.Completion Ω]
    (e : L →ₐ[K] Ω) (e' : M →ₐ[K] Ω)
    (he : ∀ x : L, e' (algebraMap L M x) = e x) (a : InfiniteUnitsAbove L v) :
    let p := infiniteCompletionEmbeddingPair v e
    let q := infiniteCompletionEmbeddingPair v e'
    q.2 (infiniteUnitsAboveExtension v a q.1) = p.2 (a p.1) := by
  exact congrArg (fun b : Σ w : infinitePlacesAbove L v, w.val.Completion →ₐ[v.Completion] Ω => b.2 (a b.1))
    (infiniteCompletionEmbeddingPair_transition_eq v e e' he)

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.finiteUnitsAboveExtension_completionEmbedding

#print axioms GlobalTheory.Reciprocity.infiniteUnitsAboveExtension_completionEmbedding
