import GaloisForLFunctions.HTGeometry.Distinctions.SmallCandidates

/-!
# Complete recognition of grouped and ungrouped tables

Each test uses comparisons computed on the raw items
and checks on their derived order. No observation operators
or hidden test identifiers occur in the input.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tables

open Answers Blocks Refinements

variable {X Y : Type*} {H : Set (Set X)} {A D : Set (Setoid X)}
  {L M : BooleanAlgebra X}

def grouped (A : Set (Setoid X)) :=
  Passes (Entails A) fun b => @Legal X b A

def ungrouped (H : Set (Set X)) :=
  Passes (Implies H) fun b => @Sufficient X b H

theorem grouped_test :
    grouped A ↔ ∃ b : BooleanAlgebra X,
      letI := b
      ∃ S : Set (Loss X), Answers.regional S ∧ answers '' S = A := by
  unfold grouped
  rw [exhaustive]
  · exact exists_congr fun b => @legal_iff X b A
  intro b h a
  exact Answers.computed_order b ⟨a,(@legal_iff X b A).mp h⟩

theorem ungrouped_test :
    ungrouped H ↔ ∃ b : BooleanAlgebra X,
      letI := b
      ∃! S : Set (Loss X), Answers.regional S ∧ spread S = H := by
  unfold ungrouped
  rw [exhaustive]
  · exact exists_congr fun b => @sufficient X b H
  intro b h a
  exact Blocks.computed_order b ⟨a,((@sufficient X b H).mp h).exists⟩

theorem forget_groups (h : grouped A) : ungrouped (ungroup A) := by
  obtain ⟨b,S,t,rfl⟩ := grouped_test.mp h
  letI := b
  exact ungrouped_test.mpr ⟨b,sufficient.mp ⟨generates S,(from_regional t).1⟩⟩

#print axioms grouped_test
#print axioms ungrouped_test
#print axioms forget_groups

end Tables

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
