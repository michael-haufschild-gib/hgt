import GaloisForLFunctions.HTGeometry.Distinctions.SizeOfTheCore
import Mathlib.Data.Setoid.Basic

/-!
# Which information remains after erasing the names of answers?

Keep only the fibres of each upper approximation. Refinement
of those partitions recovers the loss order. A statement has
a singleton fibre exactly when every part of it was retained.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Answers

variable {X Y : Type*} {A : Set (Setoid B)} {R T : Setoid B} {S : Set (Loss B)}

abbrev answers (u : Loss B) := Setoid.ker u.may

def Isolated {X : Type*} (R : Setoid X) (x : X) := ∀ y, R x y → y = x

theorem collision : answers u x y ↔ u.may x = u.may y := Iff.rfl

theorem same_upper (u : Loss B) (x : B) : answers u x (u.may x) := (u.twice x).symm

theorem fibers_order : answers u ≤ answers v ↔ u ≤ v := by
  constructor
  · intro h
    apply order.mpr
    intro x
    have e := collision.mp (h (same_upper u x))
    exact (v.above _).trans e.ge
  intro h
  have k (z) : v.may (u.may z) = v.may z :=
    le_antisymm ((v.keeps_may _).le.mpr (order.mp h _)) (v.mono (u.above z))
  apply Setoid.le_def.mpr
  intro x y t
  rw [collision,← k x,← k y,collision.mp t]

theorem faithful : Function.Injective (answers (B := B)) :=
  fun _ _ k => le_antisymm (fibers_order.mp k.le) (fibers_order.mp k.ge)

theorem isolated_iff : Isolated (answers u) x ↔ u.ExactOn x := by
  constructor
  · intro h
    have fixed_x : u.Keeps x := h _ (same_upper u x)
    intro y l
    have b := fixed_x.le.mpr l
    have k : answers u x (y ⊔ x ⊓ (u.may y)ᶜ) := by
      have t := split_at x (u.may y)
      rw [inf_eq_right.mpr b] at t
      rw [collision,alternative,(fixed_x.meet (u.keeps_may y).neg).eq,fixed_x.eq,t]
    have e := h _ k
    apply fixed.mpr
    have s := b.trans e.ge
    have i := (inf_eq_left.mpr s).ge
    rw [inf_sup_left,← inf_assoc,inf_right_comm,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq] at i
    exact i.trans inf_le_right
  intro h y k
  have e := (collision.mp k).symm.trans (h _ le_rfl).eq
  exact (h _ ((u.above y).trans e.le)).eq.symm.trans e

theorem isolated_bound : Isolated (answers u) x ↔ u ≤ forget xᶜ := by
  rw [isolated_iff,exact_outside,compl_compl]

theorem isolated_forget (a : Wide r) :
    Isolated (answers (forget r)) x ↔ x ≤ rᶜ := by
  rw [isolated_bound,a.le,le_compl_iff_le_compl]

theorem full_fiber (n : x ≠ ⊥) (l : x ≤ r) : (forget r).may x = r := by
  change flatten r x = r
  rw [flatten,if_neg (fun d => n (d.eq_bot_of_le l)),sup_eq_right.mpr l]

theorem inside_fiber (n : z ≠ ⊥) (l : z ≤ r) :
    answers (forget r) x z ↔ x ≠ ⊥ ∧ x ≤ r := by
  rw [collision,full_fiber n l]
  refine ⟨fun e => ⟨?_,((forget r).above x).trans e.le⟩,fun k => full_fiber k.1 k.2⟩
  rintro rfl
  rw [(forget r).keeps_bot.eq] at e
  exact n (bot_unique (l.trans e.ge))

#print axioms fibers_order
#print axioms faithful
#print axioms isolated_iff
#print axioms isolated_bound
#print axioms isolated_forget
#print axioms full_fiber
#print axioms inside_fiber

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
