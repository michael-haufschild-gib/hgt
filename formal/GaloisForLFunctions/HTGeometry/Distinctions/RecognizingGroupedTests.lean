import GaloisForLFunctions.HTGeometry.Distinctions.OrderAndBlocks
import GaloisForLFunctions.HTGeometry.Distinctions.RecognizingAnswerPartitions

/-!
# Recognizing grouped readings on a given logic

Each equality relation can be tested separately by
avoidance and largest members. Regional equality compares
whether two inputs have the same outside and both meet or
both miss the region.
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

def HasRegions (A : Set (Setoid B)) :=
  ∀ r : B, ∃ R ∈ A, ∀ x y, R x y ↔ flatten r x = flatten r y

def Legal (A : Set (Setoid B)) :=
  HasRegions A ∧ ∀ R ∈ A, Reciprocal R ∧ Peaks R

def readings (A : Set (Setoid B)) := {u : Loss B | answers u ∈ A}

theorem readings_image (S : Set (Loss B)) : readings (answers '' S) = S := by
  ext u
  exact ⟨fun ⟨_,l,e⟩ => faithful e ▸ l,fun t => ⟨_,t,rfl⟩⟩

theorem Legal.exact_image (k : Legal A) : answers '' readings A = A := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u,h,rfl⟩
    exact h
  intro R h
  obtain ⟨u,rfl,_⟩ := by_maxima.mpr (k.2 _ h)
  exact ⟨u,h,rfl⟩

theorem regions_test : HasRegions A ↔ regional (readings A) := by
  constructor
  · intro h r
    obtain ⟨R,n,g⟩ := h r
    have e : R = answers (forget r) := Setoid.ext g
    exact (show answers (forget r) ∈ A from e ▸ n)
  exact fun k r => ⟨_,k r,fun _ _ => Iff.rfl⟩

theorem legal_image (a : regional S) : Legal (answers '' S) := by
  refine ⟨regions_test.mpr (by rw [readings_image]; exact a),?_⟩
  rintro _ ⟨u,_,rfl⟩
  exact ⟨reciprocal_answers u,answer_peaks u⟩

theorem legal_iff :
    Legal A ↔ ∃ S : Set (Loss B), regional S ∧ answers '' S = A := by
  refine ⟨fun k => ⟨_,regions_test.mp k.1,k.exact_image⟩,?_⟩
  rintro ⟨S,a,rfl⟩
  exact legal_image a

theorem legal_unique :
    Legal A ↔ ∃! S : Set (Loss B), regional S ∧ answers '' S = A := by
  rw [legal_iff]
  refine ⟨?_,fun m => m.exists⟩
  rintro ⟨S,p,rfl⟩
  exact ⟨_,⟨p,rfl⟩,fun T h =>
    (readings_image T).symm.trans ((congrArg readings h.2).trans (readings_image S))⟩

#print axioms readings_image
#print axioms Legal.exact_image
#print axioms regions_test
#print axioms legal_image
#print axioms legal_iff
#print axioms legal_unique

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
