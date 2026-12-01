import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.MaximalJacquet
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.OrderedBlockCoordinates

/-! Nonzero Jacquet modules with maximal block count can be put in
ordered coordinates without changing the radical or its refinements. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {k : Type} [Field k] {n : ℕ}

private theorem blockUnipotentRadical_congr {a b : Fin n → ℕ}
    (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) :
    blockUnipotentRadical k a = blockUnipotentRadical k b := by
  ext u
  simp only [mem_blockUnipotentRadical, h]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V)

theorem exists_ordered_maximalJacquet [Nontrivial V] :
    ∃ (m : ℕ) (d : Fin m → ℕ) (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n),
      Nontrivial (JacquetModule (parabolicLabel d e) ρ) ∧
        ∀ c : Fin n → ℕ,
          (∃ i j, parabolicLabel d e i = parabolicLabel d e j ∧ c i ≠ c j) →
          Subsingleton (JacquetModule (refineBlockLabels (parabolicLabel d e) c) ρ) := by
  obtain ⟨b, hb, hzero⟩ := exists_maximalJacquetLabels ρ
  obtain ⟨m, d, e, h⟩ := exists_orderedBlockCoordinates b
  let β := parabolicLabel d e
  have hEq (i j : Fin n) : β i = β j ↔ b i = b j := by
    rw [le_antisymm_iff, le_antisymm_iff, h i j, h j i]
  have hLt (i j : Fin n) : β i < β j ↔ b i < b j := by
    rw [lt_iff_not_ge, lt_iff_not_ge, h j i]
  have hN : blockUnipotentRadical k β = blockUnipotentRadical k b :=
    blockUnipotentRadical_congr h
  have hNT : Nontrivial (JacquetModule β ρ) := by
    change Nontrivial (Coinvariants (ρ.comp (blockUnipotentRadical k β).subtype))
    rw [hN]
    exact hb
  refine ⟨m, d, e, hNT, fun c hsplit => ?_⟩
  have hN' : blockUnipotentRadical k (refineBlockLabels β c) =
      blockUnipotentRadical k (refineBlockLabels b c) :=
    blockUnipotentRadical_congr fun i j => by
      rw [refineBlockLabels_le_iff, refineBlockLabels_le_iff, hEq, hLt]
  obtain ⟨i, j, hij, hc⟩ := hsplit
  change Subsingleton (Coinvariants (ρ.comp (blockUnipotentRadical k (refineBlockLabels β c)).subtype))
  rw [hN']
  exact hzero c ⟨i, j, (hEq i j).mp hij, hc⟩

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_ordered_maximalJacquet
