import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingTower
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionEmbeddingTower
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalIdeleActions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleExtensionComposition

/-! Idele scalar extension preserves the coordinates over each base place. -/

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

noncomputable def finiteUnitsAboveExtension (v : HeightOneSpectrum (𝓞 K)) :
    FiniteUnitsAbove L v →* FiniteUnitsAbove M v :=
  MonoidHom.pi fun u =>
    haveI : u.val.asIdeal.LiesOver (u.val.under (𝓞 L)).asIdeal := ⟨rfl⟩
    (Units.map (AdicLiesOver.completionMap (u.val.under (𝓞 L)) u.val).toMonoidHom).comp
      (Pi.evalMonoidHom (fun w : finitePlacesAbove L v => (w.val.adicCompletion L)ˣ)
        (finitePlaceBelow v u))

noncomputable def infiniteUnitsAboveExtension (v : InfinitePlace K) :
    InfiniteUnitsAbove L v →* InfiniteUnitsAbove M v :=
  MonoidHom.pi fun u =>
    haveI : u.val.1.LiesOver (u.val.comap (algebraMap L M)).1 := ⟨rfl⟩
    (Units.map (algebraMap (u.val.comap (algebraMap L M)).Completion u.val.Completion).toMonoidHom).comp
      (Pi.evalMonoidHom (fun w : infinitePlacesAbove L v => w.val.Completionˣ)
        (infinitePlaceBelow v u))

theorem finiteUnitsAboveExtension_proj (v : HeightOneSpectrum (𝓞 K)) (x : IdeleGroup L) :
    finiteUnitsAboveExtension v (finiteProjAbove v x) =
      finiteProjAbove v (IdeleGroup.extension L M x) := by
  funext u
  apply Units.ext
  rfl

theorem infiniteUnitsAboveExtension_proj (v : InfinitePlace K) (x : IdeleGroup L) :
    infiniteUnitsAboveExtension v (infiniteProjAbove v x) =
      infiniteProjAbove v (IdeleGroup.extension L M x) := by
  funext u
  apply Units.ext
  rfl

end GlobalTheory.Reciprocity
