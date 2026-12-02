import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteIdeleGaloisModules
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionDecompositionGroup
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionDecompositionGroup

/-! A field isomorphism acts on each idele coordinate through the
corresponding completion map. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain GroundTheory.ProfCoh
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

section FieldEquivalence

variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (e : E ≃+* L)

private def finitePlaceComap (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 E) :=
  letI : Algebra E L := e.toRingHom.toAlgebra
  w.under (𝓞 E)

private def finiteCompletionMap (w : HeightOneSpectrum (𝓞 L)) :
    (finitePlaceComap e w).adicCompletion E →+* w.adicCompletion L :=
  letI : Algebra E L := e.toRingHom.toAlgebra
  letI : w.asIdeal.LiesOver (finitePlaceComap e w).asIdeal := ⟨rfl⟩
  AdicLiesOver.completionMap (finitePlaceComap e w) w

private theorem finiteCompletionMap_algebraMap (w : HeightOneSpectrum (𝓞 L)) (a : E) :
    finiteCompletionMap e w (algebraMap E ((finitePlaceComap e w).adicCompletion E) a) =
      algebraMap L (w.adicCompletion L) (e a) := by
  letI : Algebra E L := e.toRingHom.toAlgebra
  letI : w.asIdeal.LiesOver (finitePlaceComap e w).asIdeal := ⟨rfl⟩
  exact AdicLiesOver.completionMap_algebraMap (finitePlaceComap e w) w a

private theorem continuous_finiteCompletionMap (w : HeightOneSpectrum (𝓞 L)) :
    Continuous (finiteCompletionMap e w) := by
  letI : Algebra E L := e.toRingHom.toAlgebra
  letI : w.asIdeal.LiesOver (finitePlaceComap e w).asIdeal := ⟨rfl⟩
  exact AdicLiesOver.continuous_completionMap (finitePlaceComap e w) w

private def infiniteCompletionMap (w : InfinitePlace L) :
    (w.comap e.toRingHom).Completion →+* w.Completion :=
  letI : Algebra E L := e.toRingHom.toAlgebra
  letI : w.1.LiesOver (w.comap e.toRingHom).1 := ⟨rfl⟩
  NumberField.LiesOver.completionMap

private theorem infiniteCompletionMap_algebraMap (w : InfinitePlace L) (a : E) :
    infiniteCompletionMap e w (algebraMap E (w.comap e.toRingHom).Completion a) =
      algebraMap L w.Completion (e a) := by
  letI : Algebra E L := e.toRingHom.toAlgebra
  letI : w.1.LiesOver (w.comap e.toRingHom).1 := ⟨rfl⟩
  exact NumberField.LiesOver.completionMap_coe (WithAbs.toAbs (w.comap e.toRingHom).1 a)

private theorem continuous_infiniteCompletionMap (w : InfinitePlace L) :
    Continuous (infiniteCompletionMap e w) := by
  letI : Algebra E L := e.toRingHom.toAlgebra
  letI : w.1.LiesOver (w.comap e.toRingHom).1 := ⟨rfl⟩
  exact NumberField.LiesOver.continuous_completionMap

private theorem coe_finiteProj_equivOfRingEquiv (x : IdeleGroup E) (w : HeightOneSpectrum (𝓞 L)) :
    (IdeleGroup.finiteProj w (IdeleGroup.equivOfRingEquiv e x) : w.adicCompletion L) =
      finiteCompletionMap e w (IdeleGroup.finiteProj (finitePlaceComap e w) x) :=
  rfl

private theorem coe_infiniteProj_equivOfRingEquiv (x : IdeleGroup E) (w : InfinitePlace L) :
    (IdeleGroup.infiniteProj w (IdeleGroup.equivOfRingEquiv e x) : w.Completion) =
      infiniteCompletionMap e w (IdeleGroup.infiniteProj (w.comap e.toRingHom) x) :=
  rfl

end FieldEquivalence

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev comapFinitePlace (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L)) :=
  finitePlaceComap σ.toRingEquiv w

abbrev finiteConjugateMap (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L)) :=
  finiteCompletionMap σ.toRingEquiv w

theorem finiteConjugateMap_algebraMap (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L)) (a : L) :
    finiteConjugateMap σ w (algebraMap L ((comapFinitePlace σ w).adicCompletion L) a) =
      algebraMap L (w.adicCompletion L) (σ a) :=
  finiteCompletionMap_algebraMap σ.toRingEquiv w a

theorem continuous_finiteConjugateMap (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L)) :
    Continuous (finiteConjugateMap σ w) :=
  continuous_finiteCompletionMap σ.toRingEquiv w

theorem under_comapFinitePlace (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L)) :
    (comapFinitePlace σ w).under (𝓞 K) = w.under (𝓞 K) := by
  apply HeightOneSpectrum.ext
  ext a
  change RingOfIntegers.mapRingHom σ.toRingHom (algebraMap (𝓞 K) (𝓞 L) a) ∈ w.asIdeal ↔
    algebraMap (𝓞 K) (𝓞 L) a ∈ w.asIdeal
  have h : RingOfIntegers.mapRingHom σ.toRingHom (algebraMap (𝓞 K) (𝓞 L) a) =
      algebraMap (𝓞 K) (𝓞 L) a := Subtype.ext (σ.commutes (a : K))
  rw [h]

abbrev infiniteConjugateMap (σ : Gal(L/K)) (w : InfinitePlace L) :=
  infiniteCompletionMap σ.toRingEquiv w

theorem infiniteConjugateMap_algebraMap (σ : Gal(L/K)) (w : InfinitePlace L) (a : L) :
    infiniteConjugateMap σ w (algebraMap L (w.comap σ.toRingHom).Completion a) =
      algebraMap L w.Completion (σ a) :=
  infiniteCompletionMap_algebraMap σ.toRingEquiv w a

theorem continuous_infiniteConjugateMap (σ : Gal(L/K)) (w : InfinitePlace L) :
    Continuous (infiniteConjugateMap σ w) :=
  continuous_infiniteCompletionMap σ.toRingEquiv w

omit [NumberField K] [NumberField L] in
theorem comap_comap_algEquiv (σ : Gal(L/K)) (w : InfinitePlace L) :
    (w.comap σ.toRingHom).comap (algebraMap K L) = w.comap (algebraMap K L) := by
  ext a
  change w (σ (algebraMap K L a)) = w (algebraMap K L a)
  rw [σ.commutes]

namespace IdeleGroup

theorem coe_finiteProj_smul (σ : Gal(L/K)) (x : IdeleGroup L) (w : HeightOneSpectrum (𝓞 L)) :
    (finiteProj w (σ • x) : w.adicCompletion L) =
      finiteConjugateMap σ w (finiteProj (comapFinitePlace σ w) x) :=
  coe_finiteProj_equivOfRingEquiv σ.toRingEquiv x w

theorem coe_infiniteProj_smul (σ : Gal(L/K)) (x : IdeleGroup L) (w : InfinitePlace L) :
    (infiniteProj w (σ • x) : w.Completion) =
      infiniteConjugateMap σ w (infiniteProj (w.comap σ.toRingHom) x) :=
  coe_infiniteProj_equivOfRingEquiv σ.toRingEquiv x w

end IdeleGroup

end GlobalTheory.Reciprocity
