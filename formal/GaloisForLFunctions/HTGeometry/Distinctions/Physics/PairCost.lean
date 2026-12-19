import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.CutCriterion
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.InteractionPulse

/-!
# Exact fixed preparation cost for detecting a new interaction

A pair list works at one nonperiodic date exactly if every cut
uncrossed by the active measurements has zero alternating sign.
If this fails, even every date combined can fail to show any change.
The minimum number of pairs for a d-site term is exactly 2^d − 1.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Sampling Real

variable {V : Type*} [DecidableEq V] {s : Finset V}
  {R : Finset (Finset V × Finset V)}

/-- Orient the alternating test to be +1 at the full corner. -/
def charge (s i : Finset V) := (-1 : ℤ) ^ s.card * contrast s i

/-- A finite partition test for the supplied list. Only measured
edges crossing the active predicate count. -/
def BalancedList (s : Finset V) (R : Finset (Finset V × Finset V)) :=
  BalancedCuts (charge s) (fun i => s ⊆ i) R

private theorem charge_ne_zero (s i : Finset V) (p : i ⊆ s) : charge s i ≠ 0 := by
  rw [charge,contrast,if_pos p]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))

theorem list_lower (h : BalancedList s R) : 2 ^ s.card - 1 ≤ R.card := by
  have p (i) (m : i ∈ s.powerset.erase s) : ¬s ⊆ i :=
    fun e => (mem_erase.mp m).1 (Subset.antisymm (mem_powerset.mp (mem_erase.mp m).2) e)
  have b := BalancedCuts.card_le h (s.powerset.erase s) p
    (fun i m => charge_ne_zero _ _ (mem_powerset.mp (mem_erase.mp m).2))
  rwa [card_erase_of_mem (mem_powerset.mpr (Subset.refl _)),card_powerset] at b

variable [Fintype V]

private theorem unit_charge (s : Finset V) :
    (∑ i : Finset V, if s ⊆ i then charge s i else 0) = 1 := by
  rw [sum_eq_single s]
  · rw [if_pos (Subset.refl _),charge,contrast,if_pos (Subset.refl _),← mul_pow]
    simp
  · intro i _ n
    by_cases p : s ⊆ i
    · have q : ¬i ⊆ s := fun e => n (Subset.antisymm e p)
      rw [if_pos p,charge,contrast,if_neg q,mul_zero]
    exact if_neg p
  exact fun p => (p (mem_univ _)).elim

private theorem weighted (s : Finset V) (E : Finset V → ℝ) :
    (∑ i, (charge s i : ℝ) * E i) = 0 ↔
      finiteTorusCharacterDetuning (contrast s) E = 0 := by
  simp only [charge,Int.cast_mul,mul_assoc,← mul_sum,finiteTorusCharacterDetuning]
  have n : (((-1 : ℤ) ^ s.card : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr
    (pow_ne_zero _ (by decide))
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left n,fun h => by rw [h,mul_zero]⟩

/-- Success at all nonperiodic dates and every null background. -/
def TestsAddition (s : Finset V) (R : Finset (Finset V × Finset V)) :=
  ∀ E : Finset V → ℝ, finiteTorusCharacterDetuning (contrast s) E = 0 →
    ∀ r t : ℝ, sin (t*r/2) ≠ 0 →
      ∃ i j, (i,j) ∈ R ∧ snapshot (pair i j) (addTerm E s r) t ≠ snapshot (pair i j) E t

/-- Failure gives an adversarial table defeating every date at once. -/
theorem missed_list_all_times (n : ¬BalancedList s R) (r : ℝ) :
    ∃ E : Finset V → ℝ, finiteTorusCharacterDetuning (contrast s) E = 0 ∧
      ∀ t i j, (i,j) ∈ R →
        snapshot (pair i j) (addTerm E s r) t = snapshot (pair i j) E t := by
  obtain ⟨E,a,h⟩ := missed_cut (A := fun i => s ⊆ i) n (unit_charge s) r
  refine ⟨E,(weighted s E).mp a,fun t i j m => ?_⟩
  rw [pair_snapshot,pair_snapshot]
  exact h t i j m

/-- The complete criterion at an arbitrary date and coupling.
One dependence is combinatorial and the other is an integral turn. -/
theorem tests_at_iff (s : Finset V) (R : Finset (Finset V × Finset V)) (r t : ℝ) :
    (∀ E : Finset V → ℝ, finiteTorusCharacterDetuning (contrast s) E = 0 →
      ∃ i j, (i,j) ∈ R ∧ snapshot (pair i j) (addTerm E s r) t ≠ snapshot (pair i j) E t) ↔
      BalancedList s R ∧ sin (t*r/2) ≠ 0 := by
  constructor
  · intro h
    constructor
    · by_contra n
      obtain ⟨E,b,e⟩ := missed_list_all_times n r
      obtain ⟨i,j,m,u⟩ := h E b
      exact u (e t i j m)
    intro n
    have a : finiteTorusCharacterDetuning (contrast s) (fun _ => 0) = 0 := by
      simp [finiteTorusCharacterDetuning]
    obtain ⟨i,j,_,u⟩ := h _ a
    exact u ((invisible_iff _ s r t a).mpr (.inr (sin_eq_zero_iff.mp n)) _ (pair_probability i j))
  rintro ⟨h,p⟩ E b
  simp only [pair_snapshot]
  exact BalancedCuts.detection h (unit_charge s) ((weighted s E).mpr b) p

theorem tests_iff (s : Finset V) (R : Finset (Finset V × Finset V)) :
    TestsAddition s R ↔ BalancedList s R := by
  constructor
  · intro h
    by_contra n
    obtain ⟨E,b,e⟩ := missed_list_all_times n 1
    obtain ⟨i,j,m,u⟩ := h E b 1 π (by rw [mul_one,sin_pi_div_two]; exact one_ne_zero)
    exact u (e π i j m)
  intro h E b r t p
  simp only [pair_snapshot]
  exact BalancedCuts.detection h (unit_charge s) ((weighted s E).mpr b) p

/-- A fixed star achieves the quantitative minimax guarantee and uses
the smallest possible number of pairs. -/
theorem optimal_list (a : s.Nonempty) :
    ∃ R, TestsAddition s R ∧ R.card = 2 ^ s.card - 1 := by
  let R := (s.powerset.erase s).image fun i => (s,i)
  have h : TestsAddition s R := by
    intro E b r t p
    obtain ⟨i,m,z⟩ := (single_change_minimax a r t).1 E b
    have l : (s.powerset.erase s).card = 2 ^ s.card - 1 := by
      rw [card_erase_of_mem (mem_powerset.mpr (Subset.refl _)),card_powerset]
    have pn : 0 < 2 ^ s.card - 1 :=
      l ▸ (card_pos.mpr (show (s.powerset.erase s).Nonempty from ⟨i,m⟩))
    refine ⟨s,i,mem_image.mpr ⟨i,m,rfl⟩,fun e => ?_⟩
    rw [e,sub_self,abs_zero] at z
    exact p (sin_eq_zero_iff.mpr ((least_zero _ pn).mp
      (le_antisymm z (least_nonnegative _ pn))))
  refine ⟨R,h,le_antisymm ?_ (list_lower ((tests_iff s R).mp h))⟩
  apply card_image_le.trans
  rw [card_erase_of_mem (mem_powerset.mpr (Subset.refl _)),card_powerset]

/-- All site counts and all budgets, including the invisible constant. -/
theorem pair_cost (s : Finset V) (m : ℕ) :
    (∃ R, TestsAddition s R ∧ R.card ≤ m) ↔ s.Nonempty ∧ 2 ^ s.card - 1 ≤ m := by
  constructor
  · rintro ⟨R,h,b⟩
    refine ⟨nonempty_iff_ne_empty.mpr ?_,(list_lower ((tests_iff _ _).mp h)).trans b⟩
    intro e
    subst s
    have q : finiteTorusCharacterDetuning (contrast ∅) (fun _ : Finset V => 0) = 0 := by
      simp [finiteTorusCharacterDetuning]
    obtain ⟨i,j,_,n⟩ := h _ q 1 π (by rw [mul_one,sin_pi_div_two]; exact one_ne_zero)
    exact n ((invisible_iff _ _ _ _ q).mpr (.inl rfl) _ (pair_probability i j))
  rintro ⟨a,b⟩
  obtain ⟨R,h,e⟩ := optimal_list a
  exact ⟨R,h,e.trans_le b⟩

#print axioms list_lower
#print axioms missed_list_all_times
#print axioms tests_at_iff
#print axioms tests_iff
#print axioms optimal_list
#print axioms pair_cost

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
