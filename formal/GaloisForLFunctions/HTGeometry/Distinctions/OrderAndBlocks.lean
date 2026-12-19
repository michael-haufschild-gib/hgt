import GaloisForLFunctions.HTGeometry.Distinctions.RecognitionByComparison

/-!
# Recognizing a logic from a family of sets

The candidate order is defined on the raw labels by
membership and spans. Both the logic and the collection
of observations are unique whenever the checks succeed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Blocks

open Refinements Answers

variable {X : Type*} {H : Set (Set X)} {L : BooleanAlgebra X}

def Checks (H : Set (Set X)) (L : BooleanAlgebra X) :=
  letI := L
  Ample X ∧ Sufficient H

def Model (H : Set (Set X)) (L : BooleanAlgebra X) :=
  letI := L
  Ample X ∧ ∃ S : Set (Loss X), Answers.regional S ∧ spread S = H

def Recognized (H : Set (Set X)) :=
  ∃ t : Test (Implies H), Checks H t.logic

theorem model_checks (L : BooleanAlgebra X) : Checks H L ↔ Model H L := by
  letI := L
  refine and_congr_right fun _ => sufficient.trans ?_
  refine ⟨fun k => k.exists,?_⟩
  rintro ⟨S,r,e⟩
  exact ⟨_,⟨r,e⟩,fun T p => (grouped p.1 r).mp (p.2.trans e.symm)⟩

theorem computed_order (L : BooleanAlgebra X) (m : Model H L) :
    comparison L = Implies H := by
  letI := L
  obtain ⟨a,S,k,rfl⟩ := m
  exact funext fun _ => funext fun _ => propext (raw a k).symm

theorem recognition_of_blocks :
    Recognized H ↔ ∃! L, Model H L :=
  test_and_check model_checks computed_order

theorem all_models :
    Recognized H ↔ ∃ L, Model H L :=
  recognition_of_blocks.trans (unique_if_present computed_order).symm

theorem recognition_result (t : Test (Implies H)) (m : Checks H t.logic) :
    letI := t.logic
    ∃! S : Set (Loss X), Answers.regional S ∧ spread S = H := by
  letI := t.logic
  exact sufficient.mp m.2

#print axioms model_checks
#print axioms computed_order
#print axioms recognition_of_blocks
#print axioms all_models
#print axioms recognition_result

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
