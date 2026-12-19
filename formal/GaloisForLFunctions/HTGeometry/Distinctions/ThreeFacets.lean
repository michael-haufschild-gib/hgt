import GaloisForLFunctions.HTGeometry.Distinctions.CollisionWindow
import Mathlib.Data.Finset.Interval

/-!
# The first new relation beyond the minimum

Subtract the contrast on a whole cube from the sum on three facets.
Only the rows lying on none of those facets incur a sign change.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Physics

open Finset Contrast Contrast.Gap

variable {V U X : Type*} [DecidableEq V] [Fintype V]
  {c d : Finset V → ℝ} {K : Finset (Finset V)}
  {z : Finset V → ℤ} {k m n : ℕ} {s t : Finset V}


theorem tally_plus (z w : Finset V → ℤ) (t : Finset V) :
    tally id (z+w) t = tally id z t + tally id w t := by
  unfold tally
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by simp only [Pi.add_apply]; split <;> simp

theorem tally_minus (z w : Finset V → ℤ) (t : Finset V) :
    tally id (z-w) t = tally id z t - tally id w t := by
  unfold tally
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; split <;> simp

theorem tally_times (a : ℤ) (z : Finset V → ℤ) (t : Finset V) :
    tally id (a • z) t = a * tally id z t := by
  unfold tally
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by simp [mul_ite]

theorem vanish_contrast (h : k < s.card) :
    hidden V k (contrast s) := by
  apply hidden_iff.mpr
  intro t ht
  rw [tally_contrast, if_neg (ne_of_apply_ne card (ht.trans_lt h).ne)]

/-- Three neighbouring faces with the common enclosing contrast subtracted. -/
def around (s : Finset V) (i j l : V) :=
  contrast (s.erase i) + contrast (s.erase j) + contrast (s.erase l) - contrast s

theorem around_hidden (i j l : V) (a : k + 2 ≤ s.card) :
    hidden V k (around s i j l) := by
  apply hidden_iff.mpr
  intro t ht
  have g (v : V) : k < (s.erase v).card := by
    by_cases e : v ∈ s
    · rw [card_erase_of_mem e]; omega
    rw [erase_eq_of_notMem e]; omega
  unfold around
  rw [tally_minus,tally_plus,tally_plus]
  simp only [fun v => hidden_iff.mp (vanish_contrast (g v)) t ht,
    hidden_iff.mp (vanish_contrast (s := s) (k := k) (by omega)) t ht,add_zero,sub_zero]

omit [Fintype V] in
private theorem around_entry (s x : Finset V) (i j l : V) :
    (around s i j l x).natAbs + (contrast s x).natAbs =
      (contrast (s.erase i) x).natAbs + (contrast (s.erase j) x).natAbs +
        (contrast (s.erase l) x).natAbs + 2 * (if x ∈ Icc ({i,j,l} : Finset V) s then 1 else 0) := by
  have e : x ∈ Icc ({i,j,l} : Finset V) s ↔ (i ∈ x ∧ j ∈ x ∧ l ∈ x) ∧ x ⊆ s := by
    rw [mem_Icc]
    simp only [insert_subset_iff,singleton_subset_iff]
  simp only [around,Pi.sub_apply,Pi.add_apply,contrast,subset_erase,e]
  by_cases g : x ⊆ s
  · have r : ((-1 : ℤ)^x.card).natAbs = 1 := by simp [Int.natAbs_pow]
    by_cases x₁ : i ∈ x <;> by_cases x₂ : j ∈ x <;> by_cases x₃ : l ∈ x <;>
      simp only [g,x₁,x₂,x₃,not_true_eq_false,not_false_eq_true,
        and_true, and_false,ite_true,ite_false] <;> omega
  simp [g]

theorem around_height (hs : s.card = k + 3)
    {i j l : V} (a : i ∈ s) (b : j ∈ s) (c : l ∈ s)
    (u : i ≠ j) (v : i ≠ l) (w : j ≠ l) :
    spectralCharacterPositiveMass (around s i j l) = 3 * 2^k := by
  have e := congrArg (fun f : Finset V → ℕ => ∑ x, f x) (funext fun x =>
    around_entry s x i j l)
  have sub : ({i,j,l} : Finset V) ⊆ s := by
    simp only [insert_subset_iff,singleton_subset_iff,a,b,c,and_self]
  have q : ({i,j,l} : Finset V).card = 3 := by simp [u,v,w]
  have p := hidden_balanced (around_hidden (s := s) (k := k+1) i j l hs.ge)
  rw [sum_add_distrib, variation_balanced p,contrast_variation,sum_add_distrib,sum_add_distrib,
    sum_add_distrib, contrast_variation,contrast_variation,contrast_variation,← mul_sum,
    sum_boole, filter_mem_eq_inter,univ_inter,card_Icc_finset sub,Nat.cast_id,q,
    card_erase_of_mem a,card_erase_of_mem b,card_erase_of_mem c,hs,Nat.add_sub_cancel,
    show k + 3 - 1 = k + 2 by omega,pow_succ _ (k+2),pow_succ _ (k+1),pow_succ _ k] at e
  omega

/-- Sharpness in every ambient dimension with one extra site. -/
theorem second_example (h : k + 3 ≤ Fintype.card V) :
    ∃ z, hidden V (k+1) z ∧ spectralCharacterPositiveMass z = 3*2^k := by
  obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr
    (show k+3 ≤ (univ : Finset V).card by rwa [card_univ])
  have size := (mem_powersetCard.mp hs).2
  obtain ⟨i,a,j,b,l,c,u,v,w⟩ := two_lt_card.mp (show 2 < s.card by omega)
  exact ⟨_,around_hidden i j l size.ge,around_height size a b c u v w⟩

#print axioms tally_plus
#print axioms tally_minus
#print axioms tally_times
#print axioms vanish_contrast
#print axioms around_hidden
#print axioms around_height
#print axioms second_example

end Physics

end GaloisForLFunctions.HTGeometry.Distinctions
