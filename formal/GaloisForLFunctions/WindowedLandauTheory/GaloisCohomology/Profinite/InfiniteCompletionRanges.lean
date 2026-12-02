import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionEmbeddingTower
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteNormalIdeleLevels
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleLimitDiagonalExactness

/-! Once a finite level contains a square root of −1, its chosen
infinite completion is the entire local algebraic closure. -/

namespace GroundTheory.ProfCoh

open NumberField InfinitePlace InfinitePlace.Completion IntermediateField
open GroundTheory.Global FiniteSubfield GlobalTheory.Reciprocity
open scoped NumberField.LiesOver

noncomputable section

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K : FiniteSubfield} (v : InfinitePlace K.1)
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)

def infiniteLevelCompletionPair (p : GLevel K) :
    Σ w : infinitePlacesAbove p.1.1 v, w.val.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion :=
  letI : IsScalarTower K.1 p.1.1 ℚ̄ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  infiniteCompletionEmbeddingPair v (ι.comp (IsScalarTower.toAlgHom K.1 p.1.1 ℚ̄))

theorem infiniteLevelCompletionPair_surjective_of_square_neg_one (p : GLevel K)
    {r : p.1.1} (hr : r ^ 2 = -1) : Function.Surjective (infiniteLevelCompletionPair v ι p).2 := by
  let w := (infiniteLevelCompletionPair v ι p).1.val
  let e := (infiniteLevelCompletionPair v ι p).2
  have hw : w.IsComplex := by
    rw [← not_isReal_iff_isComplex]
    intro hreal
    let q := (ringEquivRealOfIsReal hreal).toRingHom.comp (algebraMap p.1.1 w.Completion)
    have h := congrArg q hr
    rw [map_pow, map_neg, map_one] at h
    exact (not_lt_of_ge (sq_nonneg (q r))) (h.symm ▸ (neg_lt_zero.mpr zero_lt_one))
  letI : IsAlgClosed w.Completion :=
    IsAlgClosed.of_ringEquiv ℂ _ (ringEquivComplexOfIsComplex hw).symm
  letI : Algebra w.Completion (AlgebraicClosure v.Completion) := e.toRingHom.toAlgebra
  letI : IsScalarTower v.Completion w.Completion (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x => (e.commutes x).symm
  haveI : Algebra.IsIntegral w.Completion (AlgebraicClosure v.Completion) :=
    Algebra.IsIntegral.tower_top v.Completion
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := w.Completion) (K := AlgebraicClosure v.Completion)).2

theorem exists_infiniteLevelCompletionPair_surjective :
    ∃ p₀ : GLevel K, ∀ p : GLevel K, p₀ ≤ p → Function.Surjective (infiniteLevelCompletionPair v ι p).2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ̄) two_pos
  have hfin : FiniteDimensional ℚ ℚ⟮r⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)
  obtain ⟨p₀, hp₀⟩ := GLevel.exists_le (K := K) ⟨ℚ⟮r⟯, hfin⟩
  refine ⟨p₀, fun p h => ?_⟩
  have hmem : r ∈ p.1.1 := h (hp₀ (mem_adjoin_simple_self ℚ r))
  exact infiniteLevelCompletionPair_surjective_of_square_neg_one v ι p
    (r := ⟨r, hmem⟩) (Subtype.ext hr)

end

end GroundTheory.ProfCoh
