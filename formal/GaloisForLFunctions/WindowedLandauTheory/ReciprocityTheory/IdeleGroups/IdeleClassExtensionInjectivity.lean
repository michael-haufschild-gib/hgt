import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleScalarExtension
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionTensorEquivalence
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Scalar extension on idele classes is injective. The product of
completions above a single base place detects descent of a diagonal element. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain TensorProduct
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver TensorProduct

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem finiteAdeleExtension_apply_of_liesOver
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (x : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleExtension K L x w = AdicLiesOver.completionMap v w (x v) := by
  obtain rfl : v = w.under (𝓞 K) := HeightOneSpectrum.ext (Ideal.over_def _ _)
  exact finiteAdeleExtension_apply K L x w

private theorem finiteAdeleExtension_injective : Function.Injective (finiteAdeleExtension K L) := by
  intro x y h
  refine FiniteAdeleRing.ext (K := K) fun v => ?_
  letI := v.isMaximal
  obtain ⟨P, hmax, hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  letI := hP
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  letI : w.asIdeal.LiesOver v.asIdeal := hP
  have he := congrArg (fun a : FiniteAdeleRing (𝓞 L) L => a w) h
  rw [finiteAdeleExtension_apply_of_liesOver v w, finiteAdeleExtension_apply_of_liesOver v w] at he
  exact (AdicLiesOver.completionMap v w).injective he

private theorem infiniteAdeleExtension_injective : Function.Injective (infiniteAdeleExtension K L) := by
  intro x y h
  funext v
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (k := K) (K := L) v
  letI : w.1.LiesOver (w.comap (algebraMap K L)).1 := ⟨rfl⟩
  exact (algebraMap (w.comap (algebraMap K L)).Completion w.Completion).injective (congrFun h w)

theorem IdeleGroup.extension_injective : Function.Injective (extension K L) := by
  intro x y h
  have hv := congrArg Units.val h
  exact Units.ext (Prod.ext (infiniteAdeleExtension_injective (congrArg Prod.fst hv))
    (finiteAdeleExtension_injective (congrArg Prod.snd hv)))

private theorem exists_base_of_completion_coordinates (v : HeightOneSpectrum (𝓞 K))
    (a : v.adicCompletion K) (y : L)
    (h : ∀ w : finitePlacesAbove L v,
      letI := (mem_finitePlacesAbove L v w.val).mp w.property
      AdicLiesOver.completionMap v w.val a = algebraMap L (w.val.adicCompletion L) y) :
    ∃ b : K, algebraMap K L b = y := by
  have ht : a ⊗ₜ[K] (1 : L) = (1 : v.adicCompletion K) ⊗ₜ[K] y := by
    apply (finiteCompletionTensorEquiv L v).injective
    change finiteCompletionTensorMap L v (a ⊗ₜ 1) = finiteCompletionTensorMap L v (1 ⊗ₜ y)
    simp only [finiteCompletionTensorMap_tmul, map_one, mul_one, one_mul]
    funext w
    exact h w
  let ι : K →ₗ[K] v.adicCompletion K := Algebra.linearMap K (v.adicCompletion K)
  obtain ⟨r, hr⟩ := ι.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K (v.adicCompletion K)).injective)
  have hr1 : r 1 = 1 := by
    have hx := LinearMap.congr_fun hr (1 : K)
    simpa [ι] using hx
  have ht' := congrArg (fun x => TensorProduct.lid K L (r.rTensor L x)) ht
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hr1, one_smul] at ht'
  exact ⟨r a, by simpa only [Algebra.smul_def, mul_one] using ht'⟩

private theorem mem_diagonal_of_extension (x : IdeleGroup K) (y : Lˣ)
    (h : IdeleGroup.extension K L x = IdeleGroup.diagonal L y) :
    x ∈ (IdeleGroup.diagonal K).range := by
  obtain ⟨p, hp, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal (𝓞 K)) bot_ne_top
  let v : HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)⟩
  have hcoords (w : finitePlacesAbove L v) :
      letI := (mem_finitePlacesAbove L v w.val).mp w.property
      AdicLiesOver.completionMap v w.val (x.val.2 v) =
        algebraMap L (w.val.adicCompletion L) (y : L) := by
    letI := (mem_finitePlacesAbove L v w.val).mp w.property
    have hw := congrArg (fun z : IdeleGroup L => z.val.2 w.val) h
    change finiteAdeleExtension K L x.val.2 w.val = _ at hw
    rw [finiteAdeleExtension_apply_of_liesOver v w.val] at hw
    exact hw
  obtain ⟨b, hb⟩ := exists_base_of_completion_coordinates v (x.val.2 v) (y : L) hcoords
  have hb0 : b ≠ 0 := fun h0 => y.ne_zero (by simpa [h0] using hb.symm)
  let z := Units.mk0 b hb0
  refine ⟨z, IdeleGroup.extension_injective (K := K) (L := L) ?_⟩
  rw [IdeleGroup.extension_diagonal, h]
  exact congrArg (IdeleGroup.diagonal L) (Units.ext hb)

theorem IdeleClassGroup.extension_injective : Function.Injective (extension K L) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  obtain ⟨x, rfl⟩ := mk_surjective K c
  rw [extension_mk] at hc
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).mp hc
  exact (QuotientGroup.eq_one_iff _).2 (mem_diagonal_of_extension x y hy.symm)

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.IdeleClassGroup.extension_injective
