import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionNormSigns
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicProductNorm
import Mathlib.Analysis.Real.Sqrt

/-! A norm from a complex completion to a real completion has
positive image, and any positive element is the norm of its square root. -/

noncomputable section

open NumberField InfinitePlace InfinitePlace.Completion
open scoped NumberField.LiesOver

namespace GlobalTheory.Reciprocity

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : InfinitePlace K) (hv : v.IsReal) (w : infinitePlacesAbove L v)

theorem exists_infiniteCompletion_norm_of_pos (hw : w.val.IsComplex)
    (u : v.Completionˣ) (hu : 0 < extensionEmbeddingOfIsReal hv u.val) :
    ∃ y : w.val.Completionˣ, Units.map (Algebra.norm v.Completion) y = u := by
  let e := ringEquivRealOfIsReal hv
  let t := e.symm (Real.sqrt (e u.val))
  have hu' : 0 < e u.val := hu
  have ht : t ≠ 0 := by
    intro h
    apply (Real.sqrt_pos.2 hu').ne'
    simpa only [t, RingEquiv.apply_symm_apply, map_zero] using congrArg e h
  let y := Units.map (algebraMap v.Completion w.val.Completion).toMonoidHom (Units.mk0 t ht)
  refine ⟨y, Units.ext ?_⟩
  have hwv := InfinitePlace.LiesOver.comap_eq w.val v
  have hr : w.val.IsRamified K := InfinitePlace.isRamified_iff.mpr ⟨hw, hwv.symm ▸ hv⟩
  change Algebra.norm v.Completion (algebraMap v.Completion w.val.Completion t) = u.val
  rw [Algebra.norm_algebraMap, InfinitePlace.Completion.finrank_eq_two_of_isRamified v hr]
  apply e.injective
  rw [map_pow]
  rw [show e t = Real.sqrt (e u.val) from e.apply_symm_apply _]
  exact Real.sq_sqrt hu'.le

variable [IsTotallyComplex L]

theorem infiniteLocalNorm_isPositive (y : ∀ w : infinitePlacesAbove L v, w.val.Completionˣ) :
    0 < extensionEmbeddingOfIsReal hv (infiniteLocalNorm L v y).val := by
  classical
  rw [coe_infiniteLocalNorm, map_prod]
  exact Finset.prod_pos fun w _ => realNormOfComplexCompletion_pos v w hv
    (IsTotallyComplex.isComplex w.val) (y w).ne_zero

theorem exists_infiniteLocalNorm_of_pos (u : v.Completionˣ)
    (hu : 0 < extensionEmbeddingOfIsReal hv u.val) :
    ∃ y : ∀ w : infinitePlacesAbove L v, w.val.Completionˣ, infiniteLocalNorm L v y = u := by
  classical
  obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) v
  let w' : infinitePlacesAbove L v :=
    ⟨w, (mem_infinitePlacesAbove L v w).2 ⟨congrArg Subtype.val hw⟩⟩
  obtain ⟨y, hy⟩ := exists_infiniteCompletion_norm_of_pos v hv w'
    (IsTotallyComplex.isComplex w) u hu
  refine ⟨Pi.mulSingle (M := fun w : infinitePlacesAbove L v => w.val.Completionˣ) w' y, Units.ext ?_⟩
  rw [coe_infiniteLocalNorm, Fintype.prod_eq_single w']
  · rw [Pi.mulSingle_eq_same]
    exact congrArg Units.val hy
  · intro a ha
    rw [Pi.mulSingle_eq_of_ne ha, Units.val_one, map_one]

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_infiniteLocalNorm_of_pos
