import GaloisForLFunctions.HTGeometry.Distinctions.CommonCopiesUpper

/-!
# Lower estimate for one signed difference

Every choice of new distinct rows outside the support contributes the
square of a factorial, giving a falling factorial lower estimate.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Lists

open Finset Gap

variable {X R : Type*} [Fintype X] [DecidableEq X] {m n r d : ℕ}
  {p q u : X → ℕ} {z : X → ℤ} {P : (X → ℤ) → Prop}

/-- Each active row has signed weight one in absolute value. -/
def UnitEntries (z : X → ℤ) := ∀ x, (z x).natAbs ≤ 1

def mark (S : Finset X) (x : X) : ℕ := if x ∈ S then 1 else 0

def unused (z : X → ℤ) := univ.filter fun x => z x = 0

omit [DecidableEq X] in
theorem vacant (z : X → ℤ) :
    (unused z).card = Fintype.card X - (occupied z).ncard := by
  have e : (↑(unused z) : Set X) = (occupied z)ᶜ := by
    ext x
    simp [unused,occupied]
  rw [← Set.ncard_coe_finset,e,Set.ncard_compl,Nat.card_eq_fintype_card]

omit [Fintype X] in
theorem mark_inj : Function.Injective (mark : Finset X → X → ℕ) := by
  intro S T e
  apply Finset.ext
  intro i
  have k := congrFun e i
  by_cases g : i ∈ S <;> by_cases h : i ∈ T <;> simp [mark,g,h] at k ⊢

theorem clean {S : Finset X} (h : ∑ x, z x = 0) (g : height z ≤ m)
    (a : UnitEntries z) (e : S ∈ (unused z).powersetCard (m-height z)) :
    mark S ∈ Hist X (m-height z) ∧
      orderings (gain z + mark S) (loss z + mark S) = m.factorial ^ 2 := by
  obtain ⟨l,s⟩ := mem_powersetCard.mp e
  have b : mark S ∈ Hist X (m-height z) := entries.mpr (by simp [mark,s])
  have p : no_repeats (gain z + mark S) ∧ no_repeats (loss z + mark S) := by
    constructor <;> intro i <;> have m := a i <;> simp only [gain,loss,Pi.add_apply,mark]
    all_goals
      by_cases k : i ∈ S
      · rw [if_pos k,(mem_filter.mp (l k)).2]; decide
      rw [if_neg k]
      omega
  obtain ⟨v,w⟩ := padded h g b
  exact ⟨b,by rw [orderings,multinomial_single p.1,multinomial_single p.2,
    entries.mp v,entries.mp w,sq]⟩

/-- New distinct rows provide an explicit lower estimate at every order. -/
theorem copies_lower (h : ∑ x, z x = 0) (g : height z ≤ m) (a : UnitEntries z) :
    m.factorial ^ 2 * (Fintype.card X - (occupied z).ncard).descFactorial (m-height z) ≤
    (m-height z).factorial * copies m z orderings := by
  let S := (unused z).powersetCard (m-height z)
  have bound : S.image mark ⊆ Hist X (m-height z) := by
    intro u k
    obtain ⟨T,l,rfl⟩ := mem_image.mp k
    exact (clean h g a l).1
  have l : (∑ u ∈ S.image mark, orderings (gain z + u) (loss z + u)) =
      S.card * m.factorial ^ 2 := by
    rw [sum_image mark_inj.injOn]
    trans ∑ _T ∈ S, m.factorial ^ 2
    · exact sum_congr rfl fun _ k => (clean h g a k).2
    rw [sum_const,smul_eq_mul]
  have p : S.card * m.factorial ^ 2 ≤ copies m z orderings :=
    l.ge.trans (sum_le_sum_of_subset bound)
  have r := Nat.mul_le_mul_left (m-height z).factorial p
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  dsimp only [S] at r
  rw [card_powersetCard,vacant,← mul_assoc,mul_comm _ (m.factorial ^ 2)] at r
  exact r

#print axioms vacant
#print axioms mark_inj
#print axioms clean
#print axioms copies_lower

end Contrast.Lists

end GaloisForLFunctions.HTGeometry.Distinctions
