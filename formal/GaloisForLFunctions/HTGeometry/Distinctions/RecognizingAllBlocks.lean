import GaloisForLFunctions.HTGeometry.Distinctions.PredictingTheOtherBlocks

/-!
# Recognition of all answer blocks on a given logic

Adding the exact reading is invisible on nontrivial
classes. All remaining observations are forced. The regional
readings are detected by the half-open intervals.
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

theorem Generated.closure (h : Generated H) : spread (regroup H) = H := by
  apply Set.Subset.antisymm
  · rintro E ⟨n,_,⟨u,a,rfl⟩,x,e⟩
    rcases a with rfl|t
    · obtain ⟨z,l,g⟩ := n.exists_ne x
      rw [e] at l
      exact (g l).elim
    exact (h.2 E).mpr ⟨n,_,t,Feasible.top u,(predicted n.nonempty).mpr ⟨x,e⟩⟩
  intro E a
  obtain ⟨n,D,m,t,p⟩ := (h.2 E).mp a
  obtain ⟨u,rfl,_⟩ := truth_class.mpr (h.1 D m t)
  exact ⟨n,_,⟨u,.inr m,rfl⟩,(predicted n.nonempty).mp p⟩

theorem generated_iff :
    Generated H ↔ ∃ S, spread S = H := by
  refine ⟨fun h => ⟨_,h.closure⟩,?_⟩
  rintro ⟨S,rfl⟩
  exact generates S

theorem regional_regroup (h : intervals B ⊆ H) : Answers.regional (regroup H) := by
  intro r
  rcases eq_or_ne (forget r) ⊥ with t|t
  · exact .inl t
  apply Or.inr
  apply h
  rw [← classes]
  exact reported.mpr ⟨Set.mem_range_self _,t⟩

def Sufficient (H : Set (Set B)) := Generated H ∧ intervals B ⊆ H

theorem sufficient :
    Sufficient H ↔ ∃! S : Set (Loss B), Answers.regional S ∧ spread S = H := by
  refine ⟨fun h => ⟨_,⟨regional_regroup h.2,h.1.closure⟩,?_⟩,?_⟩
  · rintro S ⟨r,e⟩
    rw [← e,complete_grouping r]
  rintro ⟨S,⟨m,rfl⟩,_⟩
  exact ⟨generates _,(from_regional m).1⟩

#print axioms Generated.closure
#print axioms generated_iff
#print axioms regional_regroup
#print axioms sufficient

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
