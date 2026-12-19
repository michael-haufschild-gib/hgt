import GaloisForLFunctions.HTGeometry.Distinctions.RecordingCountTheorem

/-!
# The two changed questions

For a first change these are the recovered readings
that can give a different value at some proposed
output. They are found without knowing which items
will be exchanged.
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

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}


open Statements.Readings.Incidence.Changes Statements.Experiments.Rows

def affected (r : Set (Sample X Z) → W) (D : X → Set X) :=
  {i : decoded r | ∃ x y, y ∈ D x ∧ family r i y ≠ family r i x}

theorem affected_eq (i j : decoded r) (n : i ≠ j) (t : Exchanges r D i j) :
    affected r D = {i,j} := by
  letI : DecidableEq (decoded r) := fun _ _ => Classical.propDecidable _
  have s {k : decoded r} (l : k ∉ affected r D) : family r k = family r (Equiv.swap i j k) := by
    funext x
    obtain ⟨y,q⟩ := t.1 x
    exact (show family r k y = family r k x from by_contra fun a =>
      l ⟨x,y,q,a⟩).symm.trans (t.2 x y q k)
  apply Set.ext
  intro k
  constructor
  · rintro ⟨x,y,p,l⟩
    by_cases h : k = i
    · exact .inl h
    by_cases m : k = j
    · exact .inr m
    have v := t.2 x y p k
    rw [Equiv.swap_apply_of_ne_of_ne h m] at v
    exact (l v).elim
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro (rfl|rfl)
  · by_contra a
    have b := s a
    rw [Equiv.swap_apply_left] at b
    exact n (Subtype.ext b)
  by_contra a
  have b := s a
  rw [Equiv.swap_apply_right] at b
  exact n (Subtype.ext b.symm)

theorem affected_as_questions (b : Binary Z) (a : Z) (p : X → X) :
    changed (Set.range (questions r a)) p = questions r a '' affected r (point p) := by
  apply Set.ext
  intro C
  constructor
  · rintro ⟨⟨i,rfl⟩,n⟩
    refine ⟨i,?_,rfl⟩
    by_contra h
    apply n
    apply Set.ext
    intro x
    have m : family r i (p x) = family r i x := by_contra fun q => h ⟨x,p x,rfl,q⟩
    change family r i (p x) = a ↔ family r i x = a
    rw [m]
  rintro ⟨i,⟨x,y,m,n⟩,rfl⟩
  cases (show y = p x from m)
  exact ⟨Set.mem_range_self _,fun t => n (b.test (a := a) (Set.ext_iff.mp t x))⟩

#print axioms affected_eq
#print axioms affected_as_questions

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
