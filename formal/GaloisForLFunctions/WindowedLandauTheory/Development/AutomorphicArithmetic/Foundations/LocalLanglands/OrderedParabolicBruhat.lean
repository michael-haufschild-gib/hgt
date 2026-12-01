import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UpperUnitriangularBruhat
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicLevi
import Mathlib.GroupTheory.DoubleCoset

/-! An ordered block parabolic contains the upper unitriangular subgroup
and all invertible diagonal matrices. Bruhat elimination therefore gives
permutation representatives for its double cosets. -/

noncomputable section

open Matrix GaloisForLFunctions.HTGeometry

namespace GlobalTheory.GLp

variable {K : Type} [Field K] {n : ℕ}

theorem standardUnipotent_le_blockParabolic (b : Fin n → ℕ) (hb : Monotone b) :
    standardUnipotent K n ≤ blockParabolic K b := by
  intro u hu i j hij
  exact ((mem_standardUnipotent_iff u).mp hu i j).1 (lt_of_not_ge fun h => not_le_of_gt hij (hb h))

private theorem diagonalMonomial_mem_blockParabolic (b : Fin n → ℕ) (c : Fin n → Kˣ) :
    matrixMonomialUnit (Equiv.refl (Fin n)) c ∈ blockParabolic K b := by
  intro i j hij
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  change signedMonomialMatrix (Equiv.refl (Fin n)) c i j = 0
  simp [signedMonomialMatrix, hne]

theorem exists_ordered_blockParabolic_doubleCoset_perm
    (b c : Fin n → ℕ) (hb : Monotone b) (hc : Monotone c) (g : GL (Fin n) K) :
    ∃ w : Equiv.Perm (Fin n),
      DoubleCoset.mk (blockParabolic K b) (blockParabolic K c) (matrixMonomialUnit w (fun _ => 1)) =
      DoubleCoset.mk (blockParabolic K b) (blockParabolic K c) g := by
  obtain ⟨l, r, w, a, h⟩ := exists_unitriangular_monomial K n g
  let d := matrixMonomialUnit (Equiv.refl (Fin n)) a
  have hwd : matrixMonomialUnit w a = matrixMonomialUnit w (fun _ => 1) * d := by
    apply Units.ext
    change signedMonomialMatrix w a = signedMonomialMatrix w (fun _ => 1) *
      signedMonomialMatrix (Equiv.refl (Fin n)) a
    simp only [signedMonomialMatrix_mul, Equiv.refl_trans, one_mul]
  refine ⟨w, (DoubleCoset.eq _ _ _ _).mpr ⟨l.val, standardUnipotent_le_blockParabolic b hb l.2,
    d * r.val, (blockParabolic K c).mul_mem (diagonalMonomial_mem_blockParabolic c a)
      (standardUnipotent_le_blockParabolic c hc r.2), ?_⟩⟩
  simp only [h, hwd, mul_assoc]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_ordered_blockParabolic_doubleCoset_perm
