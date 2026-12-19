import GaloisForLFunctions.HTGeometry.Distinctions.TransportOfBlocks
import GaloisForLFunctions.HTGeometry.Distinctions.TruthClasses

/-!
# Restoring the test names from nothing but their classes

For any collection of losses the classes containing truth
identify every nonidentity member. Only the presence of the
identity is undetectable after deleting singleton classes.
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

variable {S T : Set (Loss B)}

def spread (S : Set (Loss B)) := ungroup (answers '' S)

def regroup (H : Set (Set B)) := {u : Loss B | u = ⊥ ∨ Feasible.full u ∈ H}

theorem reported : Feasible.full u ∈ spread S ↔ u ∈ S ∧ u ≠ ⊥ := by
  constructor
  · rintro ⟨n,_,⟨v,t,rfl⟩,x,e⟩
    have a := Feasible.top u
    rw [e] at a
    have g : Feasible.full u = Feasible.full v := by
      rw [e,Feasible.truth]
      ext y
      simp only [Set.mem_setOf_eq,collision,collision.mp a]
    exact ⟨Feasible.faithful g ▸ t,Feasible.nontrivial.mp n⟩
  rintro ⟨t,n⟩
  exact ⟨Feasible.nontrivial.mpr n,_,⟨_,t,rfl⟩,⊤,Feasible.truth u⟩

theorem regroup_spread (S : Set (Loss B)) : regroup (spread S) = insert ⊥ S := by
  ext u
  change u = ⊥ ∨ Feasible.full u ∈ spread S ↔ u = ⊥ ∨ u ∈ S
  rw [reported]
  by_cases n : u = ⊥ <;> simp [n]

theorem spread_mono (h : S ⊆ insert ⊥ T) : spread S ⊆ spread T := by
  rintro D ⟨n,_,⟨u,t,rfl⟩,x,e⟩
  rcases h t with rfl|k
  · obtain ⟨y,m,a⟩ := n.exists_ne x
    rw [e] at m
    exact (a m).elim
  exact ⟨n,_,⟨_,k,rfl⟩,x,e⟩

theorem same_blocks : spread S = spread T ↔ insert ⊥ S = insert ⊥ T := by
  constructor
  · intro h
    rw [← regroup_spread,← regroup_spread T,h]
  intro h
  exact Set.Subset.antisymm (spread_mono fun _ t => h ▸ Set.mem_insert_of_mem _ t)
    (spread_mono fun _ t => h.symm ▸ Set.mem_insert_of_mem _ t)

theorem complete_grouping (t : Answers.regional S) : regroup (spread S) = S := by
  have n : forget (⊥ : B) = ⊥ := forget_zero.mpr fun p => p.1 rfl
  have m : (⊥ : Loss B) ∈ S := n ▸ t ⊥
  rw [regroup_spread,Set.insert_eq_of_mem m]

theorem grouped (a : Answers.regional S) (b : Answers.regional T) :
    spread S = spread T ↔ S = T :=
  ⟨fun t => (complete_grouping a).symm.trans ((congrArg regroup t).trans (complete_grouping b)),
    by rintro rfl; rfl⟩

#print axioms reported
#print axioms regroup_spread
#print axioms same_blocks
#print axioms complete_grouping
#print axioms grouped

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
