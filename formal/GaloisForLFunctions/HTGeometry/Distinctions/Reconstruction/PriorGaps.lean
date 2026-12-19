import Mathlib.Data.Finset.Max
import Mathlib.Data.NNReal.Basic

/-!
# How many strict cuts separate finitely many levels?

A test t distinguishes two levels a < b if it lies strictly between
them. Adding a new smallest level needs exactly one additional test
when the old list was nonempty.
-/

open scoped Classical NNReal

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorGaps

def Hits (L S : Finset ℝ≥0) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a < b → ∃ t ∈ S, a < t ∧ t < b

theorem lower {L S : Finset ℝ≥0} (e : Hits L S) : L.card - 1 ≤ S.card := by
  induction L using Finset.induction_on_min generalizing S with
  | empty => simp
  | insert a L m ih =>
    have k : a ∉ L := fun p => lt_irrefl a (m a p)
    rw [Finset.card_insert_of_notMem k]
    by_cases h : L.Nonempty
    · obtain ⟨t, u, _, v⟩ := e a (Finset.mem_insert_self _ _) (L.min' h)
        (Finset.mem_insert_of_mem (L.min'_mem h)) (m _ (L.min'_mem h))
      have r : Hits L (S.erase t) := by
        intro x p y q l
        obtain ⟨s, b, i, j⟩ := e x (Finset.mem_insert_of_mem p) y (Finset.mem_insert_of_mem q) l
        have f : t < s := (v.trans_le (L.min'_le x p)).trans i
        exact ⟨s, Finset.mem_erase.mpr ⟨f.ne', b⟩, i, j⟩
      have b := ih r
      rw [Finset.card_erase_of_mem u] at b
      have w := Finset.card_pos.mpr (show S.Nonempty from ⟨t, u⟩)
      omega
    have w := mt Finset.card_pos.mp h
    omega

theorem minimum (L : Finset ℝ≥0) : ∃ S, Hits L S ∧ S.card = L.card - 1 := by
  induction L using Finset.induction_on_min with
  | empty => exact ⟨∅, by simp [Hits], by simp⟩
  | insert a L m ih =>
    have k : a ∉ L := fun p => lt_irrefl a (m a p)
    by_cases h : L.Nonempty
    · obtain ⟨S, b, c⟩ := ih
      obtain ⟨t, u, v⟩ := exists_between (m _ (L.min'_mem h))
      have d : Hits (insert a L) (insert t S) := by
        intro x p y q l
        rcases Finset.mem_insert.mp q with rfl | r
        · rcases Finset.mem_insert.mp p with rfl | z
          · exact (lt_irrefl _ l).elim
          exact (not_lt_of_ge (m x z).le l).elim
        rcases Finset.mem_insert.mp p with rfl | w
        · exact ⟨t, Finset.mem_insert_self _ _, u, v.trans_le (L.min'_le _ r)⟩
        obtain ⟨s, e, i, j⟩ := b x w y r l
        exact ⟨s, Finset.mem_insert_of_mem e, i, j⟩
      refine ⟨_, d, le_antisymm ?_ (lower d)⟩
      rw [Finset.card_insert_of_notMem k]
      have e := Finset.card_insert_le t S
      have r := Finset.card_pos.mpr h
      omega
    have z : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst L
    exact ⟨∅, by simp [Hits], by simp⟩

#print axioms lower
#print axioms minimum

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorGaps
