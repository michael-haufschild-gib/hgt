import GaloisForLFunctions.HTGeometry.Distinctions.RecognizingGroupedTests

/-!
# Recognizing a system by equality of readings

Membership in principal cones recovers implication.
The only remaining comparisons concern intervals,
reciprocity of avoidance and greatest class members.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Answers

open Refinements

variable {X : Type*} {A : Set (Setoid X)} {L : BooleanAlgebra X}

def Checks (A : Set (Setoid X)) (L : BooleanAlgebra X) :=
  letI := L
  Ample X ∧ Legal A

def Model (A : Set (Setoid X)) (L : BooleanAlgebra X) :=
  letI := L
  Ample X ∧ ∃ S : Set (Loss X), regional S ∧ answers '' S = A

def Recognized (A : Set (Setoid X)) :=
  ∃ t : Test (Entails A), Checks A t.logic

theorem model_checks (L : BooleanAlgebra X) : Checks A L ↔ Model A L := by
  letI := L
  exact and_congr_right fun _ => legal_iff

theorem computed_order (L : BooleanAlgebra X) (m : Model A L) :
    comparison L = Entails A := by
  letI := L
  obtain ⟨a,S,k,rfl⟩ := m
  exact funext fun _ => funext fun _ => propext (implication a k).symm

theorem recognition_of_tests :
    Recognized A ↔ ∃! L, Model A L :=
  test_and_check model_checks computed_order

theorem all_models :
    Recognized A ↔ ∃ L, Model A L :=
  recognition_of_tests.trans (unique_if_present computed_order).symm

theorem same_order (t : Recognized A) :
    Blocks.Recognized (Blocks.ungroup A) ∧ Blocks.Implies (Blocks.ungroup A) = Entails A := by
  obtain ⟨L,m⟩ := all_models.mp t
  have k : Blocks.Model (Blocks.ungroup A) L := by
    letI := L
    obtain ⟨a,S,r,rfl⟩ := m
    exact ⟨a,S,r,rfl⟩
  exact ⟨Blocks.all_models.mpr ⟨L,k⟩,
    (Blocks.computed_order L k).symm.trans (computed_order L m)⟩

#print axioms model_checks
#print axioms computed_order
#print axioms recognition_of_tests
#print axioms all_models
#print axioms same_order

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
