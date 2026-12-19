import GaloisForLFunctions.HTGeometry.Distinctions.IntersectionOfBalls

/-!
# The exact diameter of a ball

Any nonempty directed difference contains two disjoint
nonempty parts. The certified radius still overestimates the
attainable differences precisely when it is an atom.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers.Simultaneous

variable {B : Type*} [CompleteBooleanAlgebra B] {u v w t : Loss B} {x y r s d : B}

theorem wide_excess (h : excess u v ≠ ⊥) : Wide (excess u v) := by
  by_contra k
  apply h
  apply le_bot_iff.mp
  apply test.mpr
  intro x m
  by_cases t : u.Keeps x
  · exact (Loss.zero.mpr t).le
  exact (k ((wide.mp (uncertain_moves t)).up (test.mp le_rfl x m))).elim

theorem wide_distance (h : u ≠ v) : Wide (distance u v) := by
  by_cases p : excess u v = ⊥
  · have b : excess v u ≠ ⊥ := fun e => h (le_antisymm (at_zero.mp p) (at_zero.mp e))
    exact (wide_excess b).up le_sup_right
  exact (wide_excess p).up le_sup_left

theorem excess_base (u : Loss B) : excess u ⊥ = u.support := by
  rw [← support,distance,at_zero.mpr (show (⊥ : Loss B) ≤ u from bot_le),sup_bot_eq]

theorem independent (h : u.Apart v) : excess u v = u.support := by
  refine le_antisymm (test.mpr fun _ _ => u.within_support _) ?_
  have m := directed_triangle u v ⊥
  rw [excess_base,excess_base,sup_comm,with_alternative,
    inf_eq_left.mpr (support_disjoint.mp h).le_compl_right] at m
  exact m

theorem addend (h : u.Apart v) : distance u h.combine = v.support := by
  have k := h.order.mp (le_refl h.combine)
  rw [distance,at_zero.mpr k.1,bot_sup_eq]
  apply le_antisymm
  · apply directed.mpr
    intro x
    change u.may (v.may x) ≤ _
    rw [h.composite]
    have e : v.may x ≤ u.may x ⊔ v.support := by
      rw [v.range x]
      exact sup_le_sup (u.above _) (v.within_support _)
    exact sup_le le_sup_left e
  rw [← independent h.symm]
  exact directed.mpr fun x =>
    (order.mp k.2 x).trans (directed.mp (le_refl (excess h.combine u)) x)

def radius (u : Loss B) (r : B) := (forget (u.must r)).support

theorem diameter (u : Loss B) (r : B) :
    distance (least u r) (greatest u r) = radius u r := addend (split u r)

theorem measured : distance u v ≤ radius u r ↔ distance u v ≤ r := by
  refine ⟨fun t => t.trans ((support_le.mpr le_rfl).trans (u.below _)),fun t => ?_⟩
  by_cases k : u = v
  · exact (zero.mpr k).le.trans bot_le
  have b := tighten.mpr t
  rw [radius,supported_region ((wide_distance k).up b)]
  exact b

theorem singleton :
    (∀ v, distance u v ≤ r → v = u) ↔ u.must r = ⊥ ∨ IsAtom (u.must r) := by
  rw [← forget_trivial,← supported_exact]
  change _ ↔ radius u r = ⊥
  constructor
  · intro k
    have a := ball.mp (center u r)
    have t := a.1.trans a.2
    rw [← diameter,zero,k _ (ball.mpr ⟨le_rfl,t⟩),k _ (ball.mpr ⟨t,le_rfl⟩)]
  intro h v t
  exact (zero.mp (le_bot_iff.mp ((measured.mpr t).trans h.le))).symm

#print axioms wide_excess
#print axioms wide_distance
#print axioms independent
#print axioms addend
#print axioms diameter
#print axioms measured
#print axioms singleton

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
