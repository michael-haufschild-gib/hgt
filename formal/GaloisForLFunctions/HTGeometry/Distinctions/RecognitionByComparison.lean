import GaloisForLFunctions.HTGeometry.Distinctions.RecognitionOfLogic
import GaloisForLFunctions.HTGeometry.Distinctions.RecognizingAllBlocks

/-!
# A test for a unique logic on a given set

When the raw observations supply a candidate comparison,
it suffices to test it and the conditions on the unique
logic obtained from that comparison.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

variable {P Q : BooleanAlgebra X → Prop}

theorem test_and_check (m : ∀ b, P b ↔ Q b) (r : ∀ b, Q b → comparison b = R) :
    (∃ t : Test R, P t.logic) ↔ ∃! b, Q b := by
  constructor
  · rintro ⟨t,s⟩
    exact ⟨_,(m _).mp s,fun b h => unique_logic (show comparison b = comparison t.logic
      from r b h)⟩
  rintro ⟨b,h,_⟩
  have t := recognition.mpr ⟨b,r b h⟩
  have e : t.logic = b := unique_logic (a := t.logic) (show R = comparison b from (r b h).symm)
  exact ⟨t,e.symm ▸ (m b).mpr h⟩

theorem unique_if_present (r : ∀ b, Q b → comparison b = R) :
    (∃ b, Q b) ↔ ∃! b, Q b :=
  ⟨fun ⟨b,k⟩ => ⟨b,k,fun c m => unique_logic ((r c m).trans (r b k).symm)⟩,
    fun m => m.exists⟩

#print axioms test_and_check
#print axioms unique_if_present

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
