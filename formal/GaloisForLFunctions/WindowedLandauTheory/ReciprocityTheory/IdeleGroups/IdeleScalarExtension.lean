import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.FiniteAdeleScalarExtension
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleCoordinates
import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances

/-! Scalar extension at each place extends adeles, ideles, and idele classes along a number-field embedding. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped NumberField.LiesOver

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

local instance (w : InfinitePlace L) : w.1.LiesOver (w.comap (algebraMap K L)).1 := ⟨rfl⟩

def infiniteAdeleExtension : InfiniteAdeleRing K →+* InfiniteAdeleRing L :=
  RingHom.pi fun w : InfinitePlace L =>
    (algebraMap (w.comap (algebraMap K L)).Completion w.Completion).comp
      (Pi.evalRingHom (fun v : InfinitePlace K => v.Completion) (w.comap (algebraMap K L)))

theorem continuous_infiniteAdeleExtension : Continuous (infiniteAdeleExtension K L) :=
  continuous_pi fun w =>
    (NumberField.LiesOver.continuous_completionMap (v := w.comap (algebraMap K L)) (w := w)).comp
      (continuous_apply (w.comap (algebraMap K L)))

local instance (w : InfinitePlace L) : IsScalarTower K L w.Completion :=
  .of_algebraMap_eq fun _ => rfl

theorem infiniteAdeleExtension_algebraMap (x : K) :
    infiniteAdeleExtension K L (algebraMap K _ x) = algebraMap L _ (algebraMap K L x) := by
  funext w
  change algebraMap (w.comap (algebraMap K L)).Completion w.Completion
      (algebraMap K (w.comap (algebraMap K L)).Completion x) =
    algebraMap L w.Completion (algebraMap K L x)
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K L]

def adeleExtension : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 L) L :=
  RingHom.prodMap (infiniteAdeleExtension K L) (finiteAdeleExtension K L)

theorem continuous_adeleExtension : Continuous (adeleExtension K L) :=
  (continuous_infiniteAdeleExtension K L).prodMap (continuous_finiteAdeleExtension K L)

theorem adeleExtension_algebraMap (x : K) :
    adeleExtension K L (algebraMap K _ x) = algebraMap L _ (algebraMap K L x) :=
  Prod.ext (infiniteAdeleExtension_algebraMap K L x) (finiteAdeleExtension_algebraMap K L x)

namespace IdeleGroup

def extension : IdeleGroup K →* IdeleGroup L :=
  Units.map (adeleExtension K L).toMonoidHom

theorem continuous_extension : Continuous (extension K L) :=
  Continuous.units_map _ (continuous_adeleExtension K L)

theorem extension_diagonal (x : Kˣ) :
    extension K L (diagonal K x) = diagonal L (Units.map (algebraMap K L).toMonoidHom x) :=
  Units.ext (adeleExtension_algebraMap K L (x : K))

end IdeleGroup

namespace IdeleClassGroup

def extension : IdeleClassGroup K →* IdeleClassGroup L :=
  QuotientGroup.map _ _ (IdeleGroup.extension K L) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨Units.map (algebraMap K L).toMonoidHom x, (IdeleGroup.extension_diagonal K L x).symm⟩)

theorem extension_mk (x : IdeleGroup K) :
    extension K L (mk K x) = mk L (IdeleGroup.extension K L x) :=
  rfl

end IdeleClassGroup

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.IdeleGroup.extension_diagonal
#print axioms GlobalTheory.Reciprocity.IdeleClassGroup.extension_mk
