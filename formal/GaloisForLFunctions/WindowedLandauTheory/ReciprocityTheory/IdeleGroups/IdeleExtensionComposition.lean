import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleScalarExtension

/-! Scalar extension commutes with composition in towers of number fields. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open IsDedekindDomain NumberField
open scoped NumberField.LiesOver

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

private theorem completionMap_comp (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (u : HeightOneSpectrum (𝓞 M)) [w.asIdeal.LiesOver v.asIdeal] [u.asIdeal.LiesOver w.asIdeal]
    [u.asIdeal.LiesOver v.asIdeal] (a : v.adicCompletion K) :
    AdicLiesOver.completionMap w u (AdicLiesOver.completionMap v w a) =
      AdicLiesOver.completionMap v u a := by
  have h := (HeightOneSpectrum.denseRange_algebraMap K v).equalizer
    ((AdicLiesOver.continuous_completionMap w u).comp (AdicLiesOver.continuous_completionMap v w))
    (AdicLiesOver.continuous_completionMap v u) (funext fun x => by
      simp only [Function.comp_apply, AdicLiesOver.completionMap_algebraMap,
        ← IsScalarTower.algebraMap_apply K L M])
  exact congrFun h a

private theorem completionMap_congr {v v' : HeightOneSpectrum (𝓞 K)} (h : v = v')
    (u : HeightOneSpectrum (𝓞 M)) [u.asIdeal.LiesOver v.asIdeal] [u.asIdeal.LiesOver v'.asIdeal]
    (x : FiniteAdeleRing (𝓞 K) K) :
    AdicLiesOver.completionMap v u (x v) = AdicLiesOver.completionMap v' u (x v') := by
  subst h
  rfl

theorem finiteAdeleExtension_comp (x : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleExtension L M (finiteAdeleExtension K L x) = finiteAdeleExtension K M x := by
  refine FiniteAdeleRing.ext (K := M) fun u => ?_
  let w := u.under (𝓞 L)
  let v := w.under (𝓞 K)
  let v' := u.under (𝓞 K)
  have hv : v = v' := HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 K) (B := 𝓞 L) u.asIdeal)
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  letI : u.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  letI : u.asIdeal.LiesOver v'.asIdeal := ⟨rfl⟩
  letI : u.asIdeal.LiesOver v.asIdeal := hv ▸ inferInstanceAs (u.asIdeal.LiesOver v'.asIdeal)
  simp only [finiteAdeleExtension_apply]
  exact (completionMap_comp v w u (x v)).trans (completionMap_congr hv u x)

private theorem infiniteCompletionMap_comp (v : InfinitePlace K) (w : InfinitePlace L) (u : InfinitePlace M)
    [w.1.LiesOver v.1] [u.1.LiesOver w.1] [u.1.LiesOver v.1] (a : v.Completion) :
    algebraMap w.Completion u.Completion (algebraMap v.Completion w.Completion a) =
      algebraMap v.Completion u.Completion a := by
  letI : IsScalarTower K L w.Completion := .of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower L M u.Completion := .of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K M u.Completion := .of_algebraMap_eq fun _ => rfl
  have h := (InfinitePlace.Completion.denseRange_coe v).equalizer
    ((NumberField.LiesOver.continuous_completionMap (v := w) (w := u)).comp
      (NumberField.LiesOver.continuous_completionMap (v := v) (w := w)))
    (NumberField.LiesOver.continuous_completionMap (v := v) (w := u)) (funext fun x => by
      change algebraMap w.Completion u.Completion
          (algebraMap v.Completion w.Completion (algebraMap K v.Completion x.ofAbs)) =
        algebraMap v.Completion u.Completion (algebraMap K v.Completion x.ofAbs)
      rw [← IsScalarTower.algebraMap_apply K v.Completion w.Completion,
        ← IsScalarTower.algebraMap_apply K v.Completion u.Completion,
        IsScalarTower.algebraMap_apply K L w.Completion,
        ← IsScalarTower.algebraMap_apply L w.Completion u.Completion,
        IsScalarTower.algebraMap_apply L M u.Completion,
        IsScalarTower.algebraMap_apply K M u.Completion,
        ← IsScalarTower.algebraMap_apply K L M])
  exact congrFun h a

private theorem infiniteCompletionMap_congr {v v' : InfinitePlace K} (hv : v = v')
    (u : InfinitePlace M) [u.1.LiesOver v.1] [u.1.LiesOver v'.1] (x : InfiniteAdeleRing K) :
    algebraMap v.Completion u.Completion (x v) = algebraMap v'.Completion u.Completion (x v') := by
  subst hv
  rfl

theorem infiniteAdeleExtension_comp (x : InfiniteAdeleRing K) :
    infiniteAdeleExtension L M (infiniteAdeleExtension K L x) = infiniteAdeleExtension K M x := by
  funext u
  let w := u.comap (algebraMap L M)
  let v := w.comap (algebraMap K L)
  let v' := u.comap (algebraMap K M)
  have hv : v = v' := by
    change (u.comap (algebraMap L M)).comap (algebraMap K L) = u.comap (algebraMap K M)
    rw [IsScalarTower.algebraMap_eq K L M]
    rfl
  letI : w.1.LiesOver v.1 := ⟨rfl⟩
  letI : u.1.LiesOver w.1 := ⟨rfl⟩
  letI : u.1.LiesOver v'.1 := ⟨rfl⟩
  letI : u.1.LiesOver v.1 := hv ▸ inferInstanceAs (u.1.LiesOver v'.1)
  exact (infiniteCompletionMap_comp v w u (x v)).trans (infiniteCompletionMap_congr hv u x)

theorem IdeleGroup.extension_comp (x : IdeleGroup K) :
    extension L M (extension K L x) = extension K M x :=
  Units.ext (Prod.ext (infiniteAdeleExtension_comp x.val.1) (finiteAdeleExtension_comp x.val.2))

theorem IdeleClassGroup.extension_comp (x : IdeleClassGroup K) :
    extension L M (extension K L x) = extension K M x := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  rw [extension_mk, extension_mk, extension_mk, IdeleGroup.extension_comp]

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.IdeleClassGroup.extension_comp
