import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingTower

/-! The selected completion is preserved by extending the target
embedding and by restricting the base through a place in a tower. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped GlobalTheory.Reciprocity.AdicLiesOver

section Target

variable {K L Ω Ω' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field Ω] [Field Ω'] [Algebra K L] [Algebra K Ω] [Algebra K Ω']
  (v : HeightOneSpectrum (𝓞 K)) [Algebra (v.adicCompletion K) Ω]
  [Algebra (v.adicCompletion K) Ω'] [IsScalarTower K (v.adicCompletion K) Ω]
  [IsScalarTower K (v.adicCompletion K) Ω']

theorem completionEmbeddingPair_comp_target
    (e : L →ₐ[K] Ω) (a : Ω →ₐ[v.adicCompletion K] Ω') :
    let P := completionEmbeddingPair v e
    (⟨P.1, a.comp P.2⟩ : Σ w : finitePlacesAbove L v, w.val.adicCompletion L →ₐ[v.adicCompletion K] Ω') =
      completionEmbeddingPair v ((a.restrictScalars K).comp e) := by
  intro P
  apply (existsUnique_completion_embedding_over v ((a.restrictScalars K).comp e)).unique
  · intro x
    exact congrArg a (completionEmbeddingPair_extends v e x)
  · exact completionEmbeddingPair_extends v _

end Target

section Base

variable {K E L Ω : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field L] [NumberField L] [Field Ω] [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]
  [Algebra (v.adicCompletion K) Ω] [Algebra (w.adicCompletion E) Ω]
  [IsScalarTower K (v.adicCompletion K) Ω] [IsScalarTower E (w.adicCompletion E) Ω]
  [IsScalarTower (v.adicCompletion K) (w.adicCompletion E) Ω]

def finitePlaceAboveBase (u : finitePlacesAbove L w) : finitePlacesAbove L v :=
  ⟨u.val, (mem_finitePlacesAbove L v u.val).2 (Ideal.LiesOver.trans u.val.asIdeal w.asIdeal v.asIdeal)⟩

theorem completionEmbeddingPair_restrict_base (e : L →ₐ[E] Ω) :
    let P := completionEmbeddingPair w e
    let u := finitePlaceAboveBase v w P.1
    letI : P.1.val.asIdeal.LiesOver v.asIdeal := (mem_finitePlacesAbove L v u.val).mp u.prop
    letI := AdicLiesOver.completionIsScalarTower v w P.1.val
    (⟨u, P.2.restrictScalars (v.adicCompletion K)⟩ :
      Σ z : finitePlacesAbove L v, z.val.adicCompletion L →ₐ[v.adicCompletion K] Ω) =
      completionEmbeddingPair v (e.restrictScalars K) := by
  intro P u
  apply (existsUnique_completion_embedding_over v (e.restrictScalars K)).unique
  · exact completionEmbeddingPair_extends w e
  · exact completionEmbeddingPair_extends v _

end Base

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.completionEmbeddingPair_comp_target
#print axioms GlobalTheory.Reciprocity.completionEmbeddingPair_restrict_base
