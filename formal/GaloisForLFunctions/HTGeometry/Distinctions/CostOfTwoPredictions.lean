import GaloisForLFunctions.HTGeometry.Distinctions.OddHistories

/-!
# When two predictions of signs have to agree

If the total excess is less than half a unit per odd
history, two minimum detectors cannot have opposite
behaviour along an entire family of parallel edges.
Otherwise one of the endpoints of each edge spends two
units in the predictions together.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] {z v : X → ℤ} {r : X → ZMod 2}

open Finset


variable {p q : X → Prop}

omit [Fintype X] in
theorem wrong_sign (a : x ∈ occupied z) (m : ¬(p x ↔ q x)) :
    2 ≤ bill z p x + bill z q x := by
  have t : z x ≠ 0 := a
  unfold bill score
  by_cases e : p x
  · rw [if_pos e,if_neg (fun u => m (iff_of_true e u))]
    omega
  rw [if_neg e,if_pos (show q x from by_contra fun u => m (iff_of_false e u))]
  omega

theorem paired_cost (e : Equiv.Perm X) (g : ∀ x ∈ occupied (residue z), e x ∈ occupied (residue z))
    (h : ∀ x ∈ occupied (residue z), (p x ↔ q x) → ¬(p (e x) ↔ q (e x))) :
    ((occupied (residue z)).ncard : ℤ) ≤ ∑ x, (bill z p x + bill z q x) := by
  let v := fun x => bill z p x + bill z q x
  have l (x : X) : 0 ≤ v x := add_nonneg (free z p x) (free z q x)
  have m (x : X) : ((if x ∈ occupied (residue z) then 1 else 0 : ℕ) : ℤ) +
      ((if x ∈ occupied (residue z) then 1 else 0 : ℕ) : ℤ) ≤ v x + v (e x) := by
    by_cases a : x ∈ occupied (residue z)
    · rw [if_pos a]
      by_cases b : p x ↔ q x
      · have k : 2 ≤ v (e x) := wrong_sign (resid_sub _ (g x a)) (h x a b)
        have := l x
        omega
      have k : 2 ≤ v x := wrong_sign (resid_sub _ a) b
      have := l (e x)
      omega
    rw [if_neg a]
    exact add_le_add (l x) (l _)
  have k := sum_le_sum (s := univ) (fun x _ => m x)
  rw [sum_add_distrib,sum_add_distrib,← Nat.cast_sum,← count,Equiv.sum_comp e v] at k
  change _ ≤ ∑ x, v x
  omega

theorem cannot_reverse_one (t : Tight F (residue z) A) (w : Tight F (residue z) B)
    (b : o ∈ occupied (residue z)) (h : Quiet F z A.ncard) (s : small z A.ncard)
    (e : Equiv.Perm X) (g : ∀ x ∈ occupied (residue z), e x ∈ occupied (residue z))
    (u : ∀ x ∈ occupied (residue z), (predict F z A o x ↔ predict F z B o x) →
      ¬(predict F z A o (e x) ↔ predict F z B o (e x))) : False := by
  have l := paired_cost e g u
  have k := le_antisymm (t.2.2 B w.1.finite w.1.1) (w.2.2 A t.1.finite t.1.1)
  have g₁ : Quiet F z B.ncard := k ▸ h
  have g₂ : small z B.ncard := k ▸ s
  rw [sum_add_distrib,cost_on_cube t b h s,cost_on_cube w b g₁ g₂,t.2.1,← k] at l
  unfold small at s
  omega


#print axioms wrong_sign
#print axioms paired_cost
#print axioms cannot_reverse_one

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
