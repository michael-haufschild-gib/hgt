import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ParabolicContinuousLeviSplit
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionKernelRestriction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ParabolicCellFiltration

/-! The intersection defining a Bruhat-cell inducing subgroup is
closed and stable under the diagonal section of the right parabolic. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    {n m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)
    (β : Fin n → ℕ) (w : Equiv.Perm (Fin n))

local notation "γ" => parabolicLabel d e
local notation "Q" => blockParabolic K γ
local notation "A" => cellIntersection (blockParabolic K β) Q (blockPermMatrix K w)

theorem isClosed_bruhatCellIntersection : IsClosed (A : Set Q) := by
  have h : (A : Set Q) = Subtype.val ⁻¹' (blockParabolic K (β ∘ w) : Set (GL (Fin n) K)) := by
    ext p
    exact conj_blockPermMatrix_mem_blockUpper_iff w
  rw [h]
  exact (isClosed_blockParabolic (β ∘ w)).preimage continuous_subtype_val

theorem blockDiagonalPart_mem_bruhatCellIntersection (p : A) :
    blockDiagonalPart e p.val ∈ A := by
  apply (conj_blockPermMatrix_mem_blockUpper_iff w).mpr
  have hp : p.val.val ∈ blockParabolic K (β ∘ w) := (conj_blockPermMatrix_mem_blockUpper_iff w).mp p.2
  intro i j hij
  change (blockDiagonalPart e p.val).val.val i j = 0
  rw [blockDiagonalPart_apply]
  split_ifs
  · exact hp hij
  · rfl

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.blockDiagonalPart_mem_bruhatCellIntersection
