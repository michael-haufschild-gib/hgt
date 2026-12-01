import Mathlib.SetTheory.Cardinal.NatCard

/-! A uniform finite bound persists under an increasing union.
Every finite sample is contained in a single member of the chain. -/

open Set

namespace UpperTheory.V.Kum

theorem finite_card_of_finsets_le {P : Type*} (b : ℕ)
    (key : ∀ T : Finset P, T.card ≤ b) : Finite P ∧ Nat.card P ≤ b := by
  classical
  have hp : Finite P := by
    by_contra h
    rw [not_finite_iff_infinite] at h
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq P (b + 1)
    have ht := key T
    rw [hT] at ht
    exact Nat.not_succ_le_self b ht
  letI := Fintype.ofFinite P
  exact ⟨hp, by rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; exact key _⟩

theorem finite_card_of_increasing_cover {P : Type*} (S : ℕ → Set P) (b : ℕ)
    (hS : Monotone S) (hc : ∀ x, ∃ n, x ∈ S n)
    (hcard : ∀ n, Finite (S n) ∧ Nat.card (S n) ≤ b) :
    Finite P ∧ Nat.card P ≤ b := by
  classical
  choose m hm using hc
  refine finite_card_of_finsets_le b (fun T => ?_)
  obtain ⟨hfin, hb⟩ := hcard (T.sup m)
  have hsub : (T : Set P) ⊆ S (T.sup m) := fun x hx =>
    hS (Finset.le_sup (f := m) hx) (hm x)
  have h := Nat.card_mono (Set.toFinite (S (T.sup m))) hsub
  have hT : Nat.card (T : Set P) = T.card := by simp
  rw [hT] at h
  exact h.trans hb

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.finite_card_of_increasing_cover
