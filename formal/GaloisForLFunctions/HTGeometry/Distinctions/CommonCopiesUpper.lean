import GaloisForLFunctions.HTGeometry.Distinctions.CountingDifferencesOfLists

/-!
# Upper estimate for one signed difference

The number of additional orderings gained from any given padding
is bounded by treating its letters as distinct from the existing ones.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Lists

open Finset Gap

variable {X R : Type*} [Fintype X] [DecidableEq X] {m n r d : ℕ}
  {p q u : X → ℕ} {z : X → ℤ} {P : (X → ℤ) → Prop}

/-- A list pair contributes the product of its two numbers of orderings. -/
def orderings (p q : X → ℕ) := Nat.multinomial univ p * Nat.multinomial univ q

def no_repeats (p : X → ℕ) := ∀ x, p x ≤ 1

omit [DecidableEq X] in
theorem multinomial_single (h : no_repeats p) :
    Nat.multinomial univ p = Nat.factorial (∑ x, p x) := by
  have e : (∏ x, Nat.factorial (p x)) = 1 := by
    apply prod_eq_one
    intro x _
    have l := h x
    rcases show p x = 0 ∨ p x = 1 by omega with a|a <;> simp [a]
  have a := Nat.multinomial_spec univ p
  rwa [e,one_mul] at a

omit [DecidableEq X] in
theorem coefficient_le (p : X → ℕ) :
    Nat.multinomial univ p ≤ Nat.factorial (∑ x, p x) :=
  Nat.le_of_dvd (Nat.factorial_pos _)
    ⟨_,(Nat.multinomial_spec univ p).symm.trans (mul_comm _ _)⟩

omit [DecidableEq X] in
theorem extend_coefficient (p u : X → ℕ) :
    Nat.factorial (∑ x, u x) * Nat.multinomial univ (p + u) ≤
      Nat.factorial (∑ x, (p + u) x) * Nat.multinomial univ u := by
  have g : (∏ x, Nat.factorial (u x)) ≤ ∏ x, Nat.factorial ((p+u) x) :=
    prod_le_prod' fun _ _ => Nat.factorial_le (Nat.le_add_left _ _)
  rw [← Nat.multinomial_spec univ u,← Nat.multinomial_spec univ (p+u),
    mul_right_comm _ (Nat.multinomial univ u)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ g)

theorem one_padding (h : ∑ x, z x = 0) (g : height z ≤ m)
    (b : u ∈ Hist X (m-height z)) :
    (m-height z).factorial * orderings (gain z + u) (loss z + u) ≤
      m.factorial ^ 2 * Nat.multinomial univ u := by
  obtain ⟨v,w⟩ := padded h g b
  have e := extend_coefficient (gain z) u
  rw [entries.mp b,entries.mp v] at e
  have l := coefficient_le (loss z + u)
  rw [entries.mp w] at l
  rw [orderings,← mul_assoc,sq,mul_right_comm m.factorial]
  exact Nat.mul_le_mul e l

theorem all_words (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) :
    (∑ u ∈ Hist X n, Nat.multinomial univ u) = Fintype.card X ^ n := by
  simpa using (sum_pow_eq_sum_piAntidiag univ (fun _ : X => (1 : ℕ)) n).symm

/-- Count all padding words. Coincidences decrease the number of orderings. -/
theorem copies_upper (h : ∑ x, z x = 0) (g : height z ≤ m) :
    (m-height z).factorial * copies m z orderings ≤
      m.factorial ^ 2 * Fintype.card X ^ (m-height z) := by
  rw [copies,← all_words,mul_sum,mul_sum]
  exact sum_le_sum fun _ b => one_padding h g b

#print axioms multinomial_single
#print axioms coefficient_le
#print axioms extend_coefficient
#print axioms one_padding
#print axioms all_words
#print axioms copies_upper

end Contrast.Lists

end GaloisForLFunctions.HTGeometry.Distinctions
