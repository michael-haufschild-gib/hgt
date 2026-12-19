import GaloisForLFunctions.HTGeometry.Distinctions.TheAlgebraOfOneSite

/-!
# The closure forced by access to a single test

A function passes a family of single-test comparisons if
on each test separately its answer agrees with some member.
The member may depend on the test. Any monoid realized on
the original points must be closed under this operation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

namespace Views

def closure (M : Set (X → X)) :=
  {f | ∀ D : Set X, ∃ g ∈ M, f ⁻¹' D = g ⁻¹' D}

def Complete (M : Set (X → X)) := closure M ⊆ M

theorem extensive : M ⊆ closure M := fun g p _ => ⟨g,p,rfl⟩

theorem idempotent (M : Set (X → X)) : closure (closure M) = closure M := by
  refine Set.Subset.antisymm (fun f a D => ?_) extensive
  obtain ⟨g,m,e⟩ := a D
  obtain ⟨k,p,h⟩ := m D
  exact ⟨k,p,e.trans h⟩

theorem mono : Monotone (closure (X := X)) := by
  intro M N m f p D
  obtain ⟨g,t,h⟩ := p D
  exact ⟨g,m t,h⟩

theorem closed_under_composition (m : Closed M) : Closed (closure M) := by
  refine ⟨extensive m.1,fun f p g q D => ?_⟩
  obtain ⟨i,b,k⟩ := p D
  obtain ⟨j,c,l⟩ := q (i ⁻¹' D)
  exact ⟨_,m.2 _ b _ c,by rw [Set.preimage_comp,k,l,Set.preimage_comp]⟩

theorem every_test (h : f ∈ closure M) (x : X) : ∃ g ∈ M, f x = g x := by
  obtain ⟨g,m,k⟩ := h {f x}
  exact ⟨g,m,(show g x = f x from (Set.ext_iff.mp k x).mp rfl).symm⟩

theorem necessary (H : Set (Set X)) (S : Set X) : Complete {f | Within H S f} := by
  intro f h
  refine ⟨fun D m => ?_,fun x n => ?_⟩
  · obtain ⟨g,k,e⟩ := h D
    rw [e]
    exact k.1 _ m
  obtain ⟨g,k,e⟩ := every_test h x
  exact k.2 (fun t => n (e.trans t))

theorem same_questions :
    f ∈ closure M ↔ ∀ D : Set X, ∃ g ∈ M, ∀ x, f x ∈ D ↔ g x ∈ D := by
  refine ⟨fun h D => ?_,fun h D => ?_⟩
  · obtain ⟨g,m,e⟩ := h D
    exact ⟨g,m,Set.ext_iff.mp e⟩
  obtain ⟨g,m,e⟩ := h D
  exact ⟨g,m,Set.ext e⟩

#print axioms extensive
#print axioms idempotent
#print axioms mono
#print axioms closed_under_composition
#print axioms every_test
#print axioms necessary
#print axioms same_questions

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
