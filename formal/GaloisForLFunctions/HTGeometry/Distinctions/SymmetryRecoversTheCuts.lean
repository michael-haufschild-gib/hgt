import GaloisForLFunctions.HTGeometry.Distinctions.TheMarkedSamples

/-!
# Symmetry makes every question identifiable

Both sides of a question cannot be properly contained
in larger sides. Otherwise two equally oriented columns
would be strictly nested. Exchanging those columns
reverses the putative strict inclusion.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}

open Statements.Experiments Statements.Experiments.Rows

variable {p q : X → X} {s t : Q → Q} {D E J : Set Q}


theorem no_inclusion (h : Symmetric a) (t : a i ⊆ a j) : a i = a j := by
  obtain ⟨p,d⟩ := valid.mp (h i j)
  have k : (p ⁻¹' a i) ⊆ (p ⁻¹' a j) := fun _ m => t m
  rw [d,d,Equiv.swap_apply_left,Equiv.swap_apply_right] at k
  exact Set.Subset.antisymm t k

theorem side_up (h : Symmetric a) (t : a i ∉ frontier (missing a)) :
    ∃ j, a i ⊆ (a j)ᶜ ∧ (a j)ᶜ ≠ a i := by
  obtain ⟨B,⟨j,rfl|rfl⟩,u,n⟩ := (by_sides a).strict t (show a i ∈ sides a from ⟨i,.inl rfl⟩)
  · exact (n (no_inclusion h u).symm).elim
  exact ⟨j,u,n⟩

theorem side_down (h : Symmetric a) (t : (a i)ᶜ ∉ frontier (missing a)) :
    ∃ j, (a i)ᶜ ⊆ a j ∧ a j ≠ (a i)ᶜ := by
  obtain ⟨B,⟨j,rfl|rfl⟩,u,n⟩ := (by_sides a).strict t
    (show (a i)ᶜ ∈ sides a from ⟨i,.inr rfl⟩)
  · exact ⟨j,u,n⟩
  exact (n (congrArg (fun S : Set X => Sᶜ)
    (no_inclusion h (Set.compl_subset_compl.mp u)))).elim

theorem side_forced (h : Symmetric a) (i : Q) : a i ∈ forced (missing a) := by
  by_contra n
  obtain ⟨j,b,w⟩ := side_up h (i := i) (fun k => n (.inl k))
  obtain ⟨k,c,d⟩ := side_down h (i := i) (fun m => n (.inr m))
  have g : a j ⊆ (a i)ᶜ := fun _ t m => b m t
  exact d (Set.Subset.antisymm ((no_inclusion h (g.trans c)).ge.trans g) c)

theorem from_one_bit (h : Symmetric a) : sides a = forced (missing a) := by
  refine Set.Subset.antisymm ?_ (by_sides a).lower
  rintro _ ⟨i,rfl|rfl⟩
  · exact side_forced h i
  exact paired_forced _ (side_forced h i)

theorem symmetric_unique (h : Symmetric a) (k : Symmetric c) :
    missing a = missing c ↔ sides a = sides c :=
  ⟨fun e => (from_one_bit h).trans ((congrArg forced e).trans (from_one_bit k).symm),same_bits⟩

theorem symmetric_least (h : Symmetric a) :
    Irredundant (missing a) (sides a) := irredundant.mpr ⟨by_sides _,from_one_bit h⟩


#print axioms no_inclusion
#print axioms side_up
#print axioms side_down
#print axioms side_forced
#print axioms from_one_bit
#print axioms symmetric_unique
#print axioms symmetric_least

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
