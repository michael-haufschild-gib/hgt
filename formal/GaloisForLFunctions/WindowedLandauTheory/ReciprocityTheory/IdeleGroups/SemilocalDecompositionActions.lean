import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.GaloisPlaceFibres

/-! On a coordinate fixed by the place stabilizer, the semilocal action
is the action of the local Galois group. The full action fixes embedded
scalars from the base completion. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem finiteConjugateMap_base (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    (u : finitePlacesAbove L v) (a : v.adicCompletion K) :
    let u' := finiteConjugatePlace v σ u
    letI : u'.val.asIdeal.LiesOver v.asIdeal := (mem_finitePlacesAbove L v u'.val).1 u'.2
    finiteConjugateMap σ u.val (AdicLiesOver.completionMap v u'.val a) =
      AdicLiesOver.completionMap v u.val a := by
  let u' := finiteConjugatePlace v σ u
  letI : u'.val.asIdeal.LiesOver v.asIdeal := (mem_finitePlacesAbove L v u'.val).1 u'.2
  have h := (denseRange_algebraMap K v).equalizer
    ((continuous_finiteConjugateMap σ u.val).comp (AdicLiesOver.continuous_completionMap v u'.val))
    (AdicLiesOver.continuous_completionMap v u.val) (funext fun b => by
      simp only [Function.comp_apply, AdicLiesOver.completionMap_algebraMap]
      exact (finiteConjugateMap_algebraMap σ u.val (algebraMap K L b)).trans
        (congrArg (algebraMap L (u.val.adicCompletion L)) (σ.commutes b)))
  exact congrFun h a

theorem infiniteConjugateMap_base (v : InfinitePlace K) (σ : Gal(L/K))
    (u : infinitePlacesAbove L v) (a : v.Completion) :
    let u' := infiniteConjugatePlace v σ u
    letI : u'.val.1.LiesOver v.1 := (mem_infinitePlacesAbove L v u'.val).1 u'.2
    infiniteConjugateMap σ u.val (algebraMap v.Completion u'.val.Completion a) =
      algebraMap v.Completion u.val.Completion a := by
  let u' := infiniteConjugatePlace v σ u
  letI : u'.val.1.LiesOver v.1 := (mem_infinitePlacesAbove L v u'.val).1 u'.2
  letI (w : infinitePlacesAbove L v) : IsScalarTower K L w.val.Completion :=
    .of_algebraMap_eq fun _ => rfl
  have h := (InfinitePlace.Completion.denseRange_coe v).equalizer
    ((continuous_infiniteConjugateMap σ u.val).comp
      (NumberField.LiesOver.continuous_completionMap (v := v) (w := u'.val)))
    (NumberField.LiesOver.continuous_completionMap (v := v) (w := u.val)) (funext fun b => by
      change infiniteConjugateMap σ u.val
          (algebraMap v.Completion u'.val.Completion (algebraMap K v.Completion b.ofAbs)) =
        algebraMap v.Completion u.val.Completion (algebraMap K v.Completion b.ofAbs)
      rw [← IsScalarTower.algebraMap_apply K v.Completion u'.val.Completion,
        ← IsScalarTower.algebraMap_apply K v.Completion u.val.Completion,
        IsScalarTower.algebraMap_apply K L u'.val.Completion,
        IsScalarTower.algebraMap_apply K L u.val.Completion]
      exact (infiniteConjugateMap_algebraMap σ u.val (algebraMap K L b.ofAbs)).trans
        (congrArg (algebraMap L u.val.Completion) (σ.commutes b.ofAbs)))
  exact congrFun h a

private def finiteCompletionCongr {w u : HeightOneSpectrum (𝓞 L)} (h : w = u) :
    w.adicCompletion L ≃+* u.adicCompletion L := h ▸ RingEquiv.refl _

private theorem continuous_finiteCompletionCongr {w u : HeightOneSpectrum (𝓞 L)} (h : w = u) :
    Continuous (finiteCompletionCongr h) := by
  subst h
  exact continuous_id

private def infiniteCompletionCongr {w u : InfinitePlace L} (h : w = u) :
    w.Completion ≃+* u.Completion := h ▸ RingEquiv.refl _

private theorem continuous_infiniteCompletionCongr {w u : InfinitePlace L} (h : w = u) :
    Continuous (infiniteCompletionCongr h) := by
  subst h
  exact continuous_id

variable [IsGalois K L]

theorem coe_finiteUnitsAbove_stabilizer (v : HeightOneSpectrum (𝓞 K))
    (u : finitePlacesAbove L v) (δ : MulAction.stabilizer Gal(L/K) u.val.asIdeal)
    (x : FiniteUnitsAbove L v) :
    ((((δ : Gal(L/K)) • x) u : (u.val.adicCompletion L)ˣ) : u.val.adicCompletion L) =
      decompositionMulEquiv v u.val δ (x u) := by
  have hu : (δ.val⁻¹ : Gal(L/K)) • u = u :=
    (mem_finiteStabilizer_iff v u δ.val⁻¹).mp (inv_mem δ.2)
  change finiteConjugatePlace v (δ.val⁻¹)⁻¹ u = u at hu
  rw [inv_inv] at hu
  let e := finiteCompletionCongr (congrArg Subtype.val hu.symm)
  have hx (q : finitePlacesAbove L v) (hq : u = q) :
      (x q : q.val.adicCompletion L) = finiteCompletionCongr (congrArg Subtype.val hq) (x u) := by
    subst q
    rfl
  rw [coe_finiteUnitsAbove_smul, hx _ hu.symm]
  have h : (finiteConjugateMap δ.val u.val).comp e.toRingHom =
      (decompositionMulEquiv v u.val δ).toRingHom := by
    apply ringHom_ext_adicCompletion u.val
      ((continuous_finiteConjugateMap δ.val u.val).comp (continuous_finiteCompletionCongr _))
      (continuous_decompositionMulEquiv v u.val δ)
    intro a
    have hmap (q : finitePlacesAbove L v) (hq : u = q) :
        finiteCompletionCongr (congrArg Subtype.val hq) (algebraMap L (u.val.adicCompletion L) a) =
          algebraMap L (q.val.adicCompletion L) a := by
      subst q
      rfl
    change finiteConjugateMap δ.val u.val (e (algebraMap L (u.val.adicCompletion L) a)) =
      decompositionMulEquiv v u.val δ (algebraMap L (u.val.adicCompletion L) a)
    rw [show e (algebraMap L (u.val.adicCompletion L) a) = _ from hmap _ hu.symm,
      finiteConjugateMap_algebraMap, decompositionMulEquiv_algebraMap]
  exact RingHom.congr_fun h (x u)

theorem coe_infiniteUnitsAbove_stabilizer (v : InfinitePlace K)
    (u : infinitePlacesAbove L v) (δ : MulAction.stabilizer Gal(L/K) u.val)
    (x : InfiniteUnitsAbove L v) :
    ((((δ : Gal(L/K)) • x) u : u.val.Completionˣ) : u.val.Completion) =
      infiniteDecompositionMulEquiv v u.val δ (x u) := by
  have hu : (δ.val⁻¹ : Gal(L/K)) • u = u :=
    (mem_infiniteStabilizer_iff v u δ.val⁻¹).mp (inv_mem δ.2)
  change infiniteConjugatePlace v (δ.val⁻¹)⁻¹ u = u at hu
  rw [inv_inv] at hu
  let e := infiniteCompletionCongr (congrArg Subtype.val hu.symm)
  have hx (q : infinitePlacesAbove L v) (hq : u = q) :
      (x q : q.val.Completion) = infiniteCompletionCongr (congrArg Subtype.val hq) (x u) := by
    subst q
    rfl
  rw [coe_infiniteUnitsAbove_smul, hx _ hu.symm]
  have h : (infiniteConjugateMap δ.val u.val).comp e.toRingHom =
      (infiniteDecompositionMulEquiv v u.val δ).toRingHom := by
    apply ringHom_ext_completion u.val
      ((continuous_infiniteConjugateMap δ.val u.val).comp (continuous_infiniteCompletionCongr _))
      (continuous_infiniteDecomposition_smul δ)
    intro a
    have hmap (q : infinitePlacesAbove L v) (hq : u = q) :
        infiniteCompletionCongr (congrArg Subtype.val hq) (algebraMap L u.val.Completion a.ofAbs) =
          algebraMap L q.val.Completion a.ofAbs := by
      subst q
      rfl
    change infiniteConjugateMap δ.val u.val (e (algebraMap L u.val.Completion a.ofAbs)) =
      infiniteDecompositionMulEquiv v u.val δ a
    rw [show e (algebraMap L u.val.Completion a.ofAbs) = _ from hmap _ hu.symm,
      infiniteConjugateMap_algebraMap, infiniteDecompositionMulEquiv_apply,
      infiniteDecomposition_smul_coe]
    rfl
  exact RingHom.congr_fun h (x u)

end GlobalTheory.Reciprocity
