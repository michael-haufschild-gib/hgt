import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockDiagonalRange
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLabelRefinement

/-! The diagonal blocks of a parabolic element give its Levi factor.
Under refinement, the Levi factor of a radical element remains in the
refined radical. -/

noncomputable section

open Matrix
open scoped Classical

namespace GlobalTheory.GLp

variable {k : Type} [Field k] {n m : ℕ} {d : Fin m → ℕ}
  (e : (Σ a : Fin m, Fin (d a)) ≃ Fin n)

local notation "β" => parabolicLabel d e

def blockDiagonalPart (p : blockParabolic k β) : blockParabolic k β :=
  blockDiagonalParabolicOver e (coordinateLeviOver d e p)

theorem blockDiagonalPart_apply (p : blockParabolic k β) (i j : Fin n) :
    (blockDiagonalPart e p).val.val i j = if β i = β j then p.val.val i j else 0 := by
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
  change Matrix.blockDiagonal' (fun a => (coordinateLeviOver d e p a).val)
    (e.symm (e ⟨a, i⟩)) (e.symm (e ⟨b, j⟩)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [parabolicLabel, Equiv.symm_apply_apply, Fin.val_inj]
  by_cases h : a = b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq, if_pos rfl]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, if_neg h]

theorem blockLevi_blockDiagonalPart (p : blockParabolic k β) :
    blockLevi (blockDiagonalPart e p) = blockLevi p := by
  funext a
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (blockDiagonalPart e p).val.val i.val j.val = p.val.val i.val j.val
  rw [blockDiagonalPart_apply, if_pos (i.2.trans j.2.symm)]

theorem blockDiagonalPart_inv_mul_mem_radical (p : blockParabolic k β) :
    ((blockDiagonalPart e p)⁻¹ * p).val ∈ blockUnipotentRadical k β := by
  apply (blockLevi_ker_mem_iff _).mp
  rw [MonoidHom.mem_ker, map_mul, map_inv, blockLevi_blockDiagonalPart, inv_mul_cancel]

theorem blockDiagonalPart_mem_radical_of_mem_refinement (c : Fin n → ℕ)
    (p : blockParabolic k β) (hp : p.val ∈ blockUnipotentRadical k (refineBlockLabels β c)) :
    (blockDiagonalPart e p).val ∈ blockUnipotentRadical k (refineBlockLabels β c) := by
  refine mem_blockUnipotentRadical.mpr fun i j hij => ?_
  change (blockDiagonalPart e p).val.val i j - (1 : Matrix (Fin n) (Fin n) k) i j = 0
  rw [blockDiagonalPart_apply]
  by_cases he : β i = β j
  · rw [if_pos he]
    exact mem_blockUnipotentRadical.mp hp i j hij
  · rw [if_neg he, Matrix.one_apply_ne (fun h => he (congrArg (parabolicLabel d e) h)), sub_zero]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.blockDiagonalPart_inv_mul_mem_radical
#print axioms GlobalTheory.GLp.blockDiagonalPart_mem_radical_of_mem_refinement
