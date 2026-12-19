import GaloisForLFunctions.HTGeometry.Distinctions.RecognitionOfBlocks
import GaloisForLFunctions.HTGeometry.Distinctions.EquivalenceOfGrouping

/-!
# Predicting every answer class from the classes through truth

Given a logic and just the classes containing truth,
test them by free replacements and least bounds. The
same bounds then generate all other answer classes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Blocks

open Answers

variable {X Y : Type*} {H K : Set (Set B)} {D E : Set B} {a p q : B}

open Feasible

variable {S : Set (Loss B)}

def Valid (D : Set B) :=
  Bounds (Free D) ∧ D = {x | Hits D x}

def Predicts (D E : Set B) :=
  ∃ m, E = {x | Least (Free D) x m}

def Generated (H : Set (Set B)) :=
  (∀ D ∈ H, ⊤ ∈ D → Valid D) ∧
    ∀ E, E ∈ H ↔ E.Nontrivial ∧ ∃ D ∈ H, ⊤ ∈ D ∧ Predicts D E

theorem from_truth :
    Least (Free (full u)) x m ↔ u.may x = m := by
  have e : Free (full u) = u.Keeps := funext fun _ => propext free
  rw [e]
  exact ⟨Least.image,fun t => t ▸ least_kept _ _⟩

theorem predicted (h : E.Nonempty) :
    Predicts (full u) E ↔ ∃ x, E = {y | answers u y x} := by
  constructor
  · rintro ⟨m,rfl⟩
    obtain ⟨x,t⟩ := h
    refine ⟨x,Set.ext fun y => ?_⟩
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,from_truth,collision,from_truth.mp t]
  rintro ⟨x,rfl⟩
  exact ⟨u.may x,Set.ext fun _ => collision.trans from_truth.symm⟩

theorem truth_member (h : D ∈ spread S) (t : ⊤ ∈ D) :
    ∃ u ∈ S, D = full u := by
  obtain ⟨_,_,⟨u,k,rfl⟩,x,rfl⟩ := h
  refine ⟨u,k,?_⟩
  rw [truth]
  ext y
  exact ⟨fun a => (answers u).trans a ((answers u).symm t),
    fun a => (answers u).trans a t⟩

theorem generates (S : Set (Loss B)) : Generated (spread S) := by
  constructor
  · intro D h l
    obtain ⟨u,_,rfl⟩ := truth_member h l
    exact truth_class.mp ⟨u,rfl,fun _ k => Feasible.faithful k.symm⟩
  intro E
  constructor
  · rintro ⟨n,_,⟨u,k,rfl⟩,x,t⟩
    have a : u ≠ ⊥ := by
      rintro rfl
      obtain ⟨z,l,g⟩ := n.exists_ne x
      rw [t] at l
      exact g l
    exact ⟨n,_,reported.mpr ⟨k,a⟩,Feasible.top u,(predicted n.nonempty).mpr ⟨x,t⟩⟩
  rintro ⟨n,D,h,l,r⟩
  obtain ⟨u,m,rfl⟩ := truth_member h l
  exact ⟨n,_,⟨u,m,rfl⟩,(predicted n.nonempty).mp r⟩

#print axioms from_truth
#print axioms predicted
#print axioms truth_member
#print axioms generates

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
