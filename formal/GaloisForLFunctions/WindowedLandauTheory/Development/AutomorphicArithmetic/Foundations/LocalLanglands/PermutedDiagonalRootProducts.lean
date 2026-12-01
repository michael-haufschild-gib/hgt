import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalDiagonalHaarValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Permutation of the diagonal reindexes products of root factors. -/

open ValuativeRel
open scoped NNReal

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ}

theorem prod_diagonalHaarValue_perm (w : Equiv.Perm (Fin n)) (a : Fin n → ℤ)
    (P Q : Fin n × Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ s : Fin n × Fin n, P s ↔ Q (w s.1, w s.2)) :
    (∏ s : {s : Fin n × Fin n // Q s},
      diagonalHaarValue K (a (w⁻¹ s.val.1)) / diagonalHaarValue K (a (w⁻¹ s.val.2))) =
      ∏ s : {s : Fin n × Fin n // P s},
        diagonalHaarValue K (a s.val.1) / diagonalHaarValue K (a s.val.2) := by
  symm
  refine Fintype.prod_equiv (Equiv.subtypeEquiv (Equiv.prodCongr w w) h) _ _ ?_
  rintro ⟨⟨i, j⟩, hij⟩
  simp

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.prod_diagonalHaarValue_perm
