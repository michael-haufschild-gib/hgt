import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePlaceFibres
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-! Scalar extension of finite adeles applies the corresponding completion map at each place above the base. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open IsDedekindDomain NumberField Filter
open scoped RestrictedProduct

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

local instance (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal :=
  ⟨rfl⟩

variable (K L)

def finiteAdeleExtension : FiniteAdeleRing (𝓞 K) K →+* FiniteAdeleRing (𝓞 L) L :=
  RestrictedProduct.mapAlongRingHom
    (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun w : HeightOneSpectrum (𝓞 L) => w.adicCompletion L)
    (B₁ := fun v => v.adicCompletionIntegers K)
    (B₂ := fun w => w.adicCompletionIntegers L)
    (HeightOneSpectrum.under (𝓞 K)) tendsto_finitePlace_under
    (fun w => AdicLiesOver.completionMap (w.under (𝓞 K)) w)
    (.of_forall fun w => AdicLiesOver.mapsTo_completionIntegers (w.under (𝓞 K)) w)

@[simp]
theorem finiteAdeleExtension_apply (x : FiniteAdeleRing (𝓞 K) K) (w : HeightOneSpectrum (𝓞 L)) :
    finiteAdeleExtension K L x w = AdicLiesOver.completionMap (w.under (𝓞 K)) w (x (w.under (𝓞 K))) :=
  rfl

theorem continuous_finiteAdeleExtension : Continuous (finiteAdeleExtension K L) :=
  RestrictedProduct.mapAlong_continuous _ _ (HeightOneSpectrum.under (𝓞 K)) tendsto_finitePlace_under _
    (.of_forall fun w => AdicLiesOver.mapsTo_completionIntegers (w.under (𝓞 K)) w)
    fun w => AdicLiesOver.continuous_completionMap (w.under (𝓞 K)) w

theorem finiteAdeleExtension_algebraMap (x : K) :
    finiteAdeleExtension K L (algebraMap K _ x) = algebraMap L _ (algebraMap K L x) := by
  apply FiniteAdeleRing.ext
  intro w
  exact AdicLiesOver.completionMap_algebraMap (w.under (𝓞 K)) w x

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.continuous_finiteAdeleExtension
#print axioms GlobalTheory.Reciprocity.finiteAdeleExtension_algebraMap
