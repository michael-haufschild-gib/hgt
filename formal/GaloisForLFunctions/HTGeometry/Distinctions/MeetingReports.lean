import GaloisForLFunctions.HTGeometry.Distinctions.TheSingleReading

/-!
# Which reports can come from one sample?

A value appearing on just one side needs an item that
produces it there without going outside the other side.
Every common value can be supplied by a reference.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {H K : I → Set (Set Z)} {R : Sample X Z → Set Z}

def Supplies (f g : X → Z) (U V : Set Z) :=
  ∀ a ∈ U, a ∉ V → ∃ x, f x = a ∧ g x ∈ V

def Meets (f g : X → Z) (U V : Set Z) :=
  Supplies f g U V ∧ Supplies g f V U

def Consistent (F : I → X → Z) (H : I → Set (Set Z)) :=
  ∀ i j U V, U ∈ H i → V ∈ H j → Meets (F i) (F j) U V → U = V

def Complete (F : I → X → Z) (H : I → Set (Set Z)) :=
  ∀ A, ∃ i, report (F i) A ∈ H i

def Saturated (F : I → X → Z) (H : I → Set (Set Z)) :=
  ∀ i U, (∀ j V, V ∈ H j → Meets (F i) (F j) U V → U = V) → U ∈ H i

def Plan (F : I → X → Z) (H : I → Set (Set Z)) :=
  Consistent F H ∧ Complete F H ∧ Saturated F H

theorem supplies (f g : X → Z) (A) : Supplies f g (report f A) (report g A) := by
  rintro _ ⟨x,m,rfl⟩ n
  cases x with
  | inl x => exact ⟨x,rfl,⟨_,m,rfl⟩⟩
  | inr x => exact (n ⟨_,m,rfl⟩).elim

theorem meets (f g : X → Z) (A) : Meets f g (report f A) (report g A) :=
  ⟨supplies _ _ _,supplies _ _ _⟩

theorem meets_iff :
    Meets f g U V ↔ ∃ A, report f A = U ∧ report g A = V := by
  refine ⟨fun h => ?_,?_⟩
  · let S := {x | f x ∈ U ∧ g x ∈ V}
    refine ⟨sample S (U ∩ V),?_⟩
    rw [at_sample,at_sample]
    constructor
    · refine Set.Subset.antisymm (Set.union_subset
        (Set.image_subset_iff.mpr fun _ m => m.1) fun _ m => m.1) ?_
      intro a t
      by_cases v : a ∈ V
      · exact .inr ⟨t,v⟩
      obtain ⟨x,rfl,k⟩ := h.1 _ t v
      exact .inl ⟨x,⟨t,k⟩,rfl⟩
    refine Set.Subset.antisymm (Set.union_subset
      (Set.image_subset_iff.mpr fun _ m => m.2) fun _ m => m.2) ?_
    intro a t
    by_cases v : a ∈ U
    · exact .inr ⟨v,t⟩
    obtain ⟨x,rfl,k⟩ := h.2 _ t v
    exact .inl ⟨x,⟨k,t⟩,rfl⟩
  rintro ⟨A,rfl,rfl⟩
  exact meets _ _ _

#print axioms supplies
#print axioms meets
#print axioms meets_iff

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
