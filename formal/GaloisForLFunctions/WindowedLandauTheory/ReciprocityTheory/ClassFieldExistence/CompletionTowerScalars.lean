import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionBaseChange

/-! The canonical embeddings of finite completions form scalar towers. -/

namespace GlobalTheory.Reciprocity.AdicLiesOver

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  (u : HeightOneSpectrum (𝓞 M)) [w.asIdeal.LiesOver v.asIdeal] [u.asIdeal.LiesOver w.asIdeal]
  [u.asIdeal.LiesOver v.asIdeal]

scoped instance completionIsScalarTower :
    IsScalarTower (v.adicCompletion K) (w.adicCompletion L) (u.adicCompletion M) := by
  apply IsScalarTower.of_algebraMap_eq
  have h := (HeightOneSpectrum.denseRange_algebraMap K v).equalizer
    (continuous_completionMap v u)
    ((continuous_completionMap w u).comp (continuous_completionMap v w)) (funext fun x => by
      simp only [Function.comp_apply, completionMap_algebraMap, ← IsScalarTower.algebraMap_apply K L M])
  exact congrFun h

end GlobalTheory.Reciprocity.AdicLiesOver
