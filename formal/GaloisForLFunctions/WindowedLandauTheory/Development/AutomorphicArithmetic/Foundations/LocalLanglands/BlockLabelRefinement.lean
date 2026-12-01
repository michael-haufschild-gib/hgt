import GaloisForLFunctions.HTGeometry.ConstitutiveSemanticTransportArityPromotion
import Mathlib.Data.Finset.Lattice.Fold

/-! Lexicographic refinement of block labels preserves the coarse order
and strictly increases the number of blocks whenever it splits a block. -/

namespace GlobalTheory.GLp

open GaloisForLFunctions.HTGeometry

variable {n : ℕ}

private def blockLabelBase (b : Fin n → ℕ) : ℕ := Finset.univ.sup b + 1

private theorem blockLabel_lt_base (b : Fin n → ℕ) (i : Fin n) :
    b i < blockLabelBase b :=
  Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))

/-- The natural label encoding the coarse and then the fine label. -/
def refineBlockLabels (a b : Fin n → ℕ) (i : Fin n) : ℕ :=
  blockLabelBase b * a i + b i

theorem refineBlockLabels_lt {a b : Fin n → ℕ} {i j : Fin n} (h : a i < a j) :
    refineBlockLabels a b i < refineBlockLabels a b j := by
  have hmul : blockLabelBase b * (a i + 1) ≤ blockLabelBase b * a j :=
    Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at hmul
  have hb := blockLabel_lt_base b i
  unfold refineBlockLabels
  omega

theorem refineBlockLabels_lt_iff_of_eq {a b : Fin n → ℕ} {i j : Fin n} (h : a i = a j) :
    refineBlockLabels a b i < refineBlockLabels a b j ↔ b i < b j := by
  simp [refineBlockLabels, h]

theorem refineBlockLabels_eq_iff {a b : Fin n → ℕ} {i j : Fin n} :
    refineBlockLabels a b i = refineBlockLabels a b j ↔ a i = a j ∧ b i = b j := by
  constructor
  · intro h
    have ha : a i = a j := by
      rcases lt_trichotomy (a i) (a j) with hij | hij | hij
      · exact ((refineBlockLabels_lt (b := b) hij).ne h).elim
      · exact hij
      · exact ((refineBlockLabels_lt (b := b) hij).ne h.symm).elim
    exact ⟨ha, by simpa [refineBlockLabels, ha] using h⟩
  · rintro ⟨ha, hb⟩
    simp [refineBlockLabels, ha, hb]

theorem refineBlockLabels_le_iff {a b : Fin n → ℕ} {i j : Fin n} :
    refineBlockLabels a b i ≤ refineBlockLabels a b j ↔
      a i < a j ∨ a i = a j ∧ b i ≤ b j := by
  rcases lt_trichotomy (a i) (a j) with hij | hij | hij
  · simp only [(refineBlockLabels_lt (b := b) hij).le, hij, true_or]
  · rw [← not_lt, refineBlockLabels_lt_iff_of_eq hij.symm, not_lt]
    simp only [hij, lt_irrefl, false_or, true_and]
  · simp only [(refineBlockLabels_lt (b := b) hij).not_ge, hij.not_gt, hij.ne',
      false_and, or_false]

theorem card_range_lt_refineBlockLabels {a b : Fin n → ℕ}
    (hsplit : ∃ i j, a i = a j ∧ b i ≠ b j) :
    Nat.card (Set.range a) < Nat.card (Set.range (refineBlockLabels a b)) :=
  reporterRange_card_lt_of_strict_refinement a (refineBlockLabels a b)
    (fun {_ _} h => (refineBlockLabels_eq_iff.mp h).1) (by
      obtain ⟨i, j, ha, hb⟩ := hsplit
      exact ⟨i, j, ha, fun h => hb (refineBlockLabels_eq_iff.mp h).2⟩)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.card_range_lt_refineBlockLabels
