import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.InfiniteCompletionRanges
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceCompletions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.RealPlaceComplexNorm

/-! The algebraic closure of a real completion has degree two. Its unit
norms are exactly the positive units. -/

namespace GroundTheory.ProfCoh

open NumberField InfinitePlace InfinitePlace.Completion
open GroundTheory.Global GlobalTheory.Reciprocity
open scoped NumberField.LiesOver

theorem realCompletion_algebraicClosure_norm (K : FiniteSubfield)
    (v : InfinitePlace K.1) (hv : v.IsReal) :
    FiniteDimensional v.Completion (AlgebraicClosure v.Completion) ∧
    Module.finrank v.Completion (AlgebraicClosure v.Completion) = 2 ∧
    ∀ a : v.Completionˣ,
      (∃ y : (AlgebraicClosure v.Completion)ˣ, Units.map (Algebra.norm v.Completion) y = a) ↔
        0 < extensionEmbeddingOfIsReal hv (a : v.Completion) := by
  let F := v.Completion
  let Ω := AlgebraicClosure F
  let ι : AlgebraicClosure ℚ →ₐ[K.1] Ω := idelePlaceLocalEmbedding (.inl v)
  obtain ⟨p, hp⟩ := exists_infiniteLevelCompletionPair_surjective v ι
  let w := (infiniteLevelCompletionPair v ι p).1
  let i := (infiniteLevelCompletionPair v ι p).2
  let e : w.val.Completion ≃ₐ[F] Ω := AlgEquiv.ofBijective i ⟨i.injective, hp p le_rfl⟩
  have hw : w.val.IsComplex := by
    rw [← not_isReal_iff_isComplex]
    intro h
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) two_pos
    let q := (ringEquivRealOfIsReal h).toRingHom.comp e.symm.toRingHom
    have he := congrArg q hr
    rw [map_pow, map_neg, map_one] at he
    exact (not_lt_of_ge (sq_nonneg (q r))) (he.symm ▸ (neg_lt_zero.mpr zero_lt_one))
  have hd : Module.finrank F w.val.Completion = 2 :=
    InfinitePlace.Completion.finrank_eq_two_of_isRamified v
      (InfinitePlace.isRamified_iff.2 ⟨hw, (InfinitePlace.LiesOver.comap_eq w.val v).symm ▸ hv⟩)
  letI : FiniteDimensional F Ω := LinearEquiv.finiteDimensional e.toLinearEquiv
  refine ⟨inferInstance, e.toLinearEquiv.finrank_eq.symm.trans hd, fun a => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    have hnorm : Algebra.norm F (e.symm (y : Ω)) = (a : F) :=
      (Algebra.norm_eq_of_algEquiv e.symm (y : Ω)).trans (congrArg Units.val hy)
    rw [← hnorm]
    exact realNormOfComplexCompletion_pos v w hv hw ((map_ne_zero e.symm).2 y.ne_zero)
  · intro ha
    obtain ⟨y, hy⟩ := exists_infiniteCompletion_norm_of_pos v hv w hw a ha
    refine ⟨Units.map e.toRingHom.toMonoidHom y, Units.ext ?_⟩
    change Algebra.norm F (e (y : w.val.Completion)) = (a : F)
    exact (Algebra.norm_eq_of_algEquiv e (y : w.val.Completion)).trans (congrArg Units.val hy)

end GroundTheory.ProfCoh


