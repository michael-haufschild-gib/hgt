import GaloisForLFunctions.HTGeometry.Distinctions.OrderAndTests
import GaloisForLFunctions.HTGeometry.Distinctions.UngroupedSymmetries

/-!
# Testing every candidate, including the smallest systems

If implication cannot be recovered there are no
comparisons except reflexivity, a bottom and a top.
Testing all choices of endpoints covers all exceptions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

def shallow (a b x y : X) := x = a ∨ x = y ∨ y = b

theorem short_order [h : BooleanAlgebra X] (m : ¬Ample X) :
    comparison h = shallow ⊥ ⊤ := by
  refine funext fun x => funext fun y => propext ?_
  constructor
  · intro t
    by_cases l : x = ⊥
    · exact .inl l
    by_cases r : y = ⊤
    · exact .inr (.inr r)
    have a : IsAtom y := by_contra fun n => m ⟨y,
      ⟨fun i => l (le_bot_iff.mp ((show x ≤ y from t).trans i.le)),n⟩,r⟩
    exact .inr (.inl ((a.le_iff_eq l).mp t))
  rintro (rfl|rfl|rfl)
  · exact bot_le
  · exact le_rfl
  exact le_top

def Passes (R : X → X → Prop) (P : BooleanAlgebra X → Prop) :=
  (∃ t : Test R, P t.logic) ∨ ∃ a b, ∃ t : Test (shallow a b), P t.logic

theorem exhaustive {P : BooleanAlgebra X → Prop}
    (r : ∀ b : BooleanAlgebra X, P b → @Ample X b → comparison b = R) :
    Passes R P ↔ ∃ b, P b := by
  constructor
  · rintro (⟨t,h⟩|⟨_,_,t,h⟩) <;> exact ⟨_,h⟩
  rintro ⟨b,h⟩
  letI := b
  have g (T : X → X → Prop) (e : comparison b = T) : ∃ t : Test T, P t.logic := by
    have t := recognition.mpr ⟨b,e⟩
    have l : t.logic = b := unique_logic (a := t.logic) (show T = comparison b from e.symm)
    exact ⟨t,l.symm ▸ h⟩
  by_cases k : Ample X
  · exact .inl (g _ (r b h k))
  exact .inr ⟨_,_,g _ (short_order k)⟩

#print axioms short_order
#print axioms exhaustive

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
