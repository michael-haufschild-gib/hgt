import GaloisForLFunctions.HTGeometry.Distinctions.PhaseMotion

/-!
# Only two nontrivial balanced populations shorten the exact return

The second frequency suffices when the population on each side
is two or three. From four onwards the fourth frequency is
also visible. Their common phase kernel then coincides with
the marked one. No nontrivial hidden return can be a mere
global exchange of the names.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

variable {z : ℂ}

theorem two_four {n : ℕ} (e : n = 2*k) (q : 4 ≤ k)
    (p : z ^ freq n 2 = 1) (r : z ^ freq n 4 = 1) : z^2 = 1 := by
  have a : freq n 2 * 2 = freq n 4 + 8 := by unfold freq; omega
  have b : freq n 2 * 2 = 8*(k-1)+4 := by unfold freq; omega
  have c : freq n 2 = 4*(k-1)+2 := by unfold freq; omega
  have w : z ^ (freq n 2 * 2) = 1 := by rw [pow_mul,p,one_pow]
  have v := w
  rw [a,pow_add,r,one_mul] at v
  rw [b,pow_add,pow_mul,v,one_pow,one_mul] at w
  rw [c,pow_add,pow_mul,w,one_pow,one_mul] at p
  exact p

variable (b : 2*k = Fintype.card X)
include b

theorem marked_balanced (p : 0 < k) : phase X k z = 1 ↔ z^2 = 1 := by
  have e : Even (Fintype.card X) := Nat.even_iff.mpr (by omega)
  by_cases h : 2 ≤ k
  · exact marked_even b.le e h
  rw [marked_return b.le,show Fintype.card X = 2 by omega]
  exact ⟨fun g => g.1 p,fun t => ⟨fun _ => t,fun _ => t⟩⟩

theorem balanced_return (z : ℂ) :
    Returns X k z ↔ (2 ≤ k → z ^ (2*(Fintype.card X-1)) = 1) ∧ (4 ≤ k → z^2 = 1) := by
  rw [seen_test b.le]
  constructor
  · intro h
    have u (q : 2 ≤ k) := h 2 q (.inr even_two)
    refine ⟨fun q => by rw [← freq_two]; exact u q,?_⟩
    intro r
    exact two_four b.symm r (u (by omega)) (h 4 r (.inr (Nat.even_iff.mpr rfl)))
  rintro ⟨a,c⟩ i l w
  have p := w.resolve_left (not_not.mpr b)
  by_cases d : 4 ≤ k
  · exact (full_test b.le z).mp ((marked_balanced b (by omega)).mpr (c d)) i l
  rw [Nat.even_iff] at p
  have t : i = 0 ∨ i = 2 := by omega
  rcases t with rfl|rfl
  · rw [freq_zero,pow_zero]
  rw [freq_two,a l]

theorem large_balanced (p : 4 ≤ k) : Returns X k z ↔ phase X k z = 1 := by
  rw [balanced_return b,marked_balanced b (by omega)]
  exact ⟨fun w => w.2 p,fun t =>
    ⟨fun _ => by rw [pow_mul,t,one_pow],fun _ => t⟩⟩

theorem small_balanced (p : 2 ≤ k) (q : k ≤ 3) :
    Returns X k z ↔ z ^ (2*(Fintype.card X-1)) = 1 := by
  rw [balanced_return b]
  exact ⟨fun w => w.1 p,fun t => ⟨fun _ => t,fun h => by omega⟩⟩

theorem trivial_balanced (p : k ≤ 1) (z : ℂ) : Returns X k z := by
  rw [balanced_return b]
  exact ⟨fun h => by omega,fun h => by omega⟩

theorem no_label_swap (p : 2 ≤ k) (z : ℂ) : phase X k z ≠ shell X k ℂ k := by
  intro h
  rw [phase,flip_spectrum b,mix_eq b.le] at h
  have one := h 1 (by omega)
  have two := h 2 p
  rw [freq_one,pow_one] at one
  rw [neg_one_sq] at two
  have d : z ^ 2 = 1 := first_two (by omega) (by rw [one,neg_one_sq]) two
  have e := even_power d (show Even (Fintype.card X) from Nat.even_iff.mpr (by omega))
  rw [e] at one
  have a : ((1 : ℂ) + 1) = 0 := add_eq_zero_iff_eq_neg.mpr one
  rw [one_add_one_eq_two] at a
  exact two_ne_zero a

omit b in
theorem return_gap (m : 2*k ≤ Fintype.card X) (p : 2 ≤ k) :
    Returns X k z ∧ phase X k z ≠ 1 ↔
      2*k = Fintype.card X ∧ k ≤ 3 ∧ z ^ (2*(Fintype.card X-1)) = 1 ∧ z^2 ≠ 1 := by
  constructor
  · rintro ⟨h,g⟩
    have a : 2*k = Fintype.card X := m.eq_or_lt.resolve_right
      fun t => g ((strict_return t _).mp h)
    have q : k ≤ 3 := by_contra fun d => g ((large_balanced a (by omega)).mp h)
    exact ⟨a,q,(small_balanced a p q).mp h,fun u => g ((marked_balanced a (by omega)).mpr u)⟩
  rintro ⟨a,q,h,u⟩
  exact ⟨(small_balanced a p q).mpr h,fun v => u ((marked_balanced a (by omega)).mp v)⟩

theorem iterates (p : 0 < k) (z : ℂ) (r : ℕ) :
    phase X k z ^ r = 1 ↔ (z^2)^r = 1 := by
  rw [← phase_pow b.le,marked_balanced b p,← pow_mul,← pow_mul,Nat.mul_comm r]

#print axioms two_four
#print axioms marked_balanced
#print axioms balanced_return
#print axioms large_balanced
#print axioms small_balanced
#print axioms trivial_balanced
#print axioms no_label_swap
#print axioms return_gap
#print axioms iterates

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
