import GaloisForLFunctions.HTGeometry.Distinctions.RecognitionOfLogic
import GaloisForLFunctions.HTGeometry.Distinctions.MovedMaximalItems

/-!
# An intrinsic completion of a profile order

Adjoin least and greatest labels. Each maximal profile
names one missing indivisible label, compared to the given
labels by failure of containment. No Boolean data enter.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Recognition

open Readings Readings.Incidence Readings.Incidence.Changes

variable {B : Type*} [BooleanAlgebra B] {H : Set (Set X)} {e : X ≃ Item B}

abbrev Maxima (R : X → X → Prop) := {x : X // ∀ y, R x y → y = x}

inductive Label (R : X → X → Prop) where
  | bottom
  | top
  | given (x : X)
  | extra (m : Maxima R)

open Label

/-- Proposed implication on the enlarged list of labels. -/
def le : Label R → Label R → Prop
  | bottom, _ => True
  | _, top => True
  | given x, given y => R x y
  | extra p, given y => ¬ R y p.val
  | extra p, extra q => p = q
  | _, _ => False

theorem le_top_label (i : Label R) : le i top := by cases i <;> trivial

theorem bottom_label (i : Label R) : le bottom i := by cases i <;> trivial

/-- Each original label must have a proper nonnull part. -/
def Divisible (R : X → X → Prop) := ∀ x : X, ∃ p : Label R, p ≠ bottom ∧
  le p (given x) ∧ p ≠ given x

/-- The ordered labels predict each test. The two given items must
cover the whole system and have a nonzero common part. -/
def predicted (R : X → X → Prop) (x : X) : Set X :=
  {y | (∀ p : Label R, le (given x) p → le (given y) p → p = top) ∧
    ∃ p : Label R, p ≠ bottom ∧ le p (given x) ∧ le p (given y)}

def ProfileOrder (R : X → X → Prop) := Test (@le X R) ∧ Divisible R

def Fits (R : X → X → Prop) (e : X ≃ Item B) :=
  ∀ x y, R x y ↔ e x ≤ e y

def Realizes (R : X → X → Prop) (e : X ≃ Item B) (l : Label R ≃ B) :=
  (∀ a b, le a b ↔ l a ≤ l b) ∧ l bottom = ⊥ ∧ l top = ⊤ ∧ ∀ x, l (given x) = (e x).val

variable {l : Label R ≃ B}

theorem Realizes.test (k : Realizes R e l) : Test (@le X R) :=
  recognition.mpr ⟨l.booleanAlgebra,funext fun a => funext fun b => propext (k.1 a b).symm⟩

theorem Realizes.ample (k : Realizes R e l) : Divisible R := by
  intro x
  obtain ⟨a,b,r,s,d,v⟩ := Profiles.divisible.mp (e x).property.1
  have g : a < (e x).val := lt_of_le_of_ne (le_sup_left.trans v.le)
    (fun z => s (d.symm.eq_bot_of_le (le_sup_right.trans (v.le.trans z.ge))))
  obtain ⟨p,rfl⟩ := l.surjective a
  rw [← k.2.2.2] at g
  exact ⟨p,fun t => r ((congrArg l t).trans k.2.1),(k.1 _ _).mpr g.le,
    fun t => g.ne (congrArg l t)⟩

theorem Realizes.order (k : Realizes R e l) : Fits R e := by
  intro x y
  have a := k.1 (given x) (given y)
  rw [k.2.2.2,k.2.2.2] at a
  exact a

#print axioms Realizes.test
#print axioms Realizes.ample
#print axioms Realizes.order

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
