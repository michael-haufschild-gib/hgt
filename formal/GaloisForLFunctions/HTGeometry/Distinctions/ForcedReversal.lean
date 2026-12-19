import GaloisForLFunctions.HTGeometry.Distinctions.AtomicLosses
import Mathlib.Order.SymmDiff

/-!
# Reversal forced by the interval of a statement

The weakest sufficient statement and strongest consequence bound
an interval. The relative complement of the original statement in
that interval is unique. It has the same endpoints, so reversal
is involutive. The derivation uses no assumed action on states.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

/-- Complement inside the interval of the two expressible bounds. -/
def turn (u : Loss B) (x : B) := u.must x ⊔ u.may x ⊓ xᶜ

theorem turn_meet (u : Loss B) (x : B) : u.turn x ⊓ x = u.must x := by
  rw [turn,inf_sup_right,inf_eq_left.mpr (u.below _),inf_assoc,
    compl_inf_eq_bot,inf_bot_eq,sup_bot_eq]

theorem turn_join (u : Loss B) (x : B) : u.turn x ⊔ x = u.may x := by
  rw [turn,sup_assoc,sup_inf_right,compl_sup_eq_top,inf_top_eq,
    sup_eq_left.mpr (u.above x),sup_eq_right.mpr ((u.below _).trans (u.above _))]

theorem unique_turn :
    u.turn x = y ↔ y ⊓ x = u.must x ∧ y ⊔ x = u.may x := by
  refine ⟨by rintro rfl; exact ⟨u.turn_meet _,u.turn_join _⟩,fun h => ?_⟩
  have a := (u.turn_meet x).trans h.1.symm
  have b := (u.turn_join x).trans h.2.symm
  exact le_antisymm (le_of_inf_le_sup_le a.le b.le) (le_of_inf_le_sup_le a.ge b.ge)

theorem turn_neg (u : Loss B) (x : B) : u.turn xᶜ = (u.turn x)ᶜ := by
  rw [unique_turn,must_compl,may_compl,← compl_sup,turn_join,← compl_inf,turn_meet]
  exact ⟨rfl,rfl⟩

theorem turn_upper (u : Loss B) (x : B) : u.may (u.turn x) = u.may x := by
  rw [turn,alternative,(u.keeps_must x).eq,inf_comm (u.may x),
    (u.keeps_may x).restrict,inf_comm (u.may xᶜ),sup_comm]
  exact (u.decompose x).symm

theorem turn_lower (u : Loss B) (x : B) : u.must (u.turn x) = u.must x := by
  rw [must,← turn_neg,turn_upper]
  rfl

theorem reversal (u : Loss B) : Function.Involutive u.turn := by
  intro x
  rw [unique_turn,inf_comm,sup_comm,turn_upper,turn_lower]
  exact ⟨u.turn_meet _,u.turn_join _⟩

theorem stationary : u.turn x = x ↔ u.Keeps x := by
  rw [unique_turn,inf_idem,sup_idem]
  exact ⟨fun h => h.2.symm,fun k => ⟨k.lower.symm,k.eq.symm⟩⟩

theorem turn_injective : Function.Injective (turn (B := B)) := by
  intro u v h
  exact ext fun x => by rw [← turn_join,← turn_join v,h]

theorem turn_difference (u : Loss B) (x : B) : u.turn x ∆ x = u.doubt x := by
  rw [symmDiff_eq_sup_sdiff_inf,sdiff_eq,turn_join,turn_meet,doubt_lower]

theorem turn_formula (u : Loss B) (x : B) : u.turn x = x ∆ u.doubt x := by
  rw [← turn_difference,symmDiff_comm x,symmDiff_symmDiff_cancel_right]

end Loss

#print axioms Loss.turn_meet
#print axioms Loss.turn_join
#print axioms Loss.unique_turn
#print axioms Loss.turn_neg
#print axioms Loss.turn_upper
#print axioms Loss.turn_lower
#print axioms Loss.reversal
#print axioms Loss.stationary
#print axioms Loss.turn_injective
#print axioms Loss.turn_difference
#print axioms Loss.turn_formula

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
