import GaloisForLFunctions.HTGeometry.Distinctions.InvisibleSymmetries

/-!
# Composition on regions of independent uncertainty

Each reversal leaves the other uncertainty unchanged. The
reversal of the common coarsening is the composition in either
order. Every pair of disjoint losses belongs to this law, including
those whose reversals do not preserve implication.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

theorem turn_below (u : Loss B) (x : B) : u.turn x ≤ u.may x :=
  le_sup_left.trans (u.turn_join _).le

def Apart.combine (h : Apart u v) : Loss B :=
  Permutes.joint (u := u) (v := v) h.mixed.swap

theorem Apart.order (h : Apart u v) : h.combine ≤ w ↔ u ≤ w ∧ v ≤ w :=
  Permutes.least (u := u) (v := v) h.mixed.swap

theorem Apart.full (h : Apart u v) (x : B) : h.combine.doubt x = u.doubt x ⊔ v.doubt x :=
  h.uncertainty x

theorem Apart.bound (h : Apart u v) (x : B) : u.doubt (v.turn x) ≤ u.doubt x := by
  have a : u.doubt (v.turn x) ≤ h.combine.doubt x := by
    rw [doubt,← turn_neg]
    exact inf_le_inf (u.mono (v.turn_below x)) (u.mono (v.turn_below xᶜ))
  rw [h.full,sup_comm,with_alternative,inf_eq_left.mpr (h _ x).le_compl_right] at a
  exact a

theorem Apart.preserved (h : Apart u v) (x : B) : u.doubt (v.turn x) = u.doubt x :=
  le_antisymm (h.bound _) (by simpa only [v.reversal _] using h.bound (v.turn x))

theorem Apart.successive (h : Apart u v) (x : B) :
    u.turn (v.turn x) = x ∆ (u.doubt x ⊔ v.doubt x) := by
  rw [turn_formula,h.preserved,turn_formula,symmDiff_assoc,symmDiff_comm (v.doubt x),
    (symmDiff_eq_sup _ _).mpr (h x x)]

theorem Apart.composition (h : Apart u v) : h.combine.turn = u.turn ∘ v.turn := by
  funext x
  rw [Function.comp_apply,h.successive,turn_formula,h.full]

theorem Apart.commutes (h : Apart u v) : Function.Commute u.turn v.turn := by
  intro x
  rw [h.successive,h.symm.successive,sup_comm]

theorem Apart.add (h : Apart u v) : h.combine.Apart w ↔ u.Apart w ∧ v.Apart w := by
  have k := h.order.mp (show h.combine ≤ h.combine from le_rfl)
  refine ⟨fun t => ⟨t.down k.1,t.down k.2⟩,fun t x y => ?_⟩
  rw [h.full]
  exact le_compl_iff_disjoint_right.mp
    (sup_le (t.1 _ y).le_compl_right (t.2 _ y).le_compl_right)

end Loss

#print axioms Loss.Apart.order
#print axioms Loss.Apart.full
#print axioms Loss.Apart.preserved
#print axioms Loss.Apart.successive
#print axioms Loss.Apart.composition
#print axioms Loss.Apart.commutes
#print axioms Loss.Apart.add

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
