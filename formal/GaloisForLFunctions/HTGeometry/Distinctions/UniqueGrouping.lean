import GaloisForLFunctions.HTGeometry.Distinctions.TwoTableTests

/-!
# The unique grouping of any recognizable family

Even where the logic is ambiguous, restoring the complete
collection of partitions from all their nontrivial blocks is
unambiguous. This works without a bound on the number of items.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tables

open Answers Blocks Refinements

variable {X Y : Type*} {H : Set (Set X)} {A D : Set (Setoid X)}
  {L M : BooleanAlgebra X}

theorem determined (k : grouped A) (l : grouped D) :
    ungroup A = ungroup D ↔ A = D := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  obtain ⟨b,S,a,rfl⟩ := grouped_test.mp k
  obtain ⟨c,T,d,rfl⟩ := grouped_test.mp l
  have u : Carries (Equiv.refl X) (ungroup (@answers X b '' S))
      (ungroup (@answers X c '' T)) := by
    rw [h]
    intro E
    have m : (Equiv.refl X) '' E = E :=
      Set.ext fun _ => ⟨fun ⟨_,p,q⟩ => (show _ = _ from q) ▸ p,fun p => ⟨_,p,rfl⟩⟩
    rw [m]
  have p := (@no_cost X b X c S T (Equiv.refl X) a d).mp u
  apply Set.ext
  intro R
  have m : shift (Equiv.refl X) R = R := Setoid.ext fun _ _ => Iff.rfl
  exact (p R).symm.trans (by rw [m])

theorem exactly_one_grouping :
    ungrouped H ↔ ∃! A : Set (Setoid X), grouped A ∧ ungroup A = H := by
  constructor
  · intro k
    obtain ⟨b,S,⟨m,rfl⟩,_⟩ := ungrouped_test.mp k
    have l : grouped (@answers X b '' S) := grouped_test.mpr ⟨_,S,m,rfl⟩
    exact ⟨_,⟨l,rfl⟩,fun _ t => (determined t.1 l).mp t.2⟩
  rintro ⟨A,⟨m,rfl⟩,_⟩
  exact forget_groups m

def restore (h : ungrouped H) : Set (Setoid X) :=
  (exactly_one_grouping.mp h).exists.choose

theorem restores (h : ungrouped H) : grouped (restore h) ∧ ungroup (restore h) = H :=
  (exactly_one_grouping.mp h).exists.choose_spec

theorem undo (h : grouped A) : restore (forget_groups h) = A :=
  (determined (restores (forget_groups h)).1 h).mp (restores (forget_groups h)).2

#print axioms determined
#print axioms exactly_one_grouping
#print axioms restores
#print axioms undo

end Tables

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
