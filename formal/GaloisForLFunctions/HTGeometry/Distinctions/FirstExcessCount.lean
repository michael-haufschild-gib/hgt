import GaloisForLFunctions.HTGeometry.Distinctions.FirstDifferencesOfLists

/-!
# Exact first excess, with arbitrary row weights

Each occupied row occurs once. The two independent orderings contribute
a factorial each. We may filter the diagrams before summing.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset Gap Lists

variable {V : Type*} [Fintype V] [DecidableEq V] {d k m r n : ℕ}
  {x y o : Finset V} {z : Finset V → ℤ}
  {F : Set (Set V) → Prop}

variable {R : Type*} [CommSemiring R]

/-- A weight on each occurrence of a row in the two lists. -/
def weighted (w : Finset V → R) (p q : Finset V → ℕ) :=
  (orderings p q : R) * ∏ x, w x ^ (p x + q x)

/-- Product of the row weights on the intrinsic support. -/
def value (w : Finset V → R) (z : Finset V → ℤ) :=
  ∏ x, w x ^ (z x).natAbs

omit [DecidableEq V] in
theorem first_term (w : Finset V → R) (h : z ∈ firsts V (k+1)) :
    weighted w (gain z) (loss z) = ((2^k : ℕ).factorial : R)^2 * value w z := by
  obtain ⟨g,e⟩ := first_iff.mp h
  have l := units h
  have a : no_repeats (gain z) := by
    intro x
    have t := l x
    unfold gain
    omega
  have b : no_repeats (loss z) := by
    intro x
    have t := l x
    unfold loss
    omega
  have r (x) : gain z x + loss z x = (z x).natAbs := by
    unfold gain loss
    omega
  rw [weighted,orderings,multinomial_single a,multinomial_single b,
    balanced (zero_sum g.2),show (∑ x, gain z x) = _ from e,e,Nat.cast_mul,sq,value]
  simp only [r]

theorem at_minimum (k : ℕ) (F : Set (Set V) → Prop) (w : Finset V → R) :
    pairs (2^k) (fun z => undetected k z ∧ F (diagram z)) (weighted w) =
    ((2^k : ℕ).factorial : R)^2 *
      ∑ z ∈ visible (2^k) (fun z => undetected k z ∧ F (diagram z)), value w z := by
  have p := Nat.two_pow_pos k
  have h := first_interval (le_refl (2^k)) (by omega) F
  rw [by_difference,mul_sum]
  refine sum_congr rfl fun z b => ?_
  have t : z ∈ survivors (k+1) F := h.le b
  rw [empty_copies (first_iff.mp t.1).2, first_term w t.1]

theorem first_count (F : Set (Set V) → Prop) (s : k < Fintype.card V) :
    pairs (2^k) (fun z => undetected k z ∧ F (diagram z)) orderings =
    (2^k : ℕ).factorial^2 * ((allowed (k+1) F).ncard * (2^(Fintype.card V-(k+1))*2)) := by
  have p := Nat.two_pow_pos k
  have e := at_minimum k F (fun _ => (1 : ℕ))
  have c := first_interval (le_refl (2^k)) (by omega) F
  have w : weighted (fun _ : Finset V => (1 : ℕ)) = orderings := by
    funext p q
    simp [weighted]
  simp only [w, Nat.cast_id,one_pow,prod_const_one,mul_one,value,sum_const,
    smul_eq_mul] at e
  rw [e,← Set.ncard_coe_finset,c,survivor_count _ s]

theorem first_total (s : k < Fintype.card V) :
    pairs (2^k) (undetected k (V := V)) orderings =
    (2^k : ℕ).factorial^2 *
      (Nat.stirlingSecond (Fintype.card V+1) (k+2) * (2^(Fintype.card V-(k+1))*2)) := by
  have e := first_count (fun _ : Set (Set V) => True) s
  simpa [allowed,arrangements_count] using e

#print axioms first_term
#print axioms at_minimum
#print axioms first_count
#print axioms first_total

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
