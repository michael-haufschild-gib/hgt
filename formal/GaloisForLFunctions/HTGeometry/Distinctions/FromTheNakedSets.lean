import GaloisForLFunctions.HTGeometry.Distinctions.PossibleAndCertain

/-!
# What is implied in every logic giving the same blocks?

With at least one block, the ungrouped rule gives the
intersection of all possible orders. Without blocks only
reflexivity is forced.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tables

open Answers Blocks Refinements

variable {X Y : Type*} {H : Set (Set X)} {A D : Set (Setoid X)}
  {L M : BooleanAlgebra X}

variable {x y z : X}

def Forced (H : Set (Set X)) (x y : X) :=
  x = y ∨ H.Nonempty ∧ Implies H x y

theorem forced_iff (k : grouped A) : Forced (ungroup A) x y ↔ Certain A x y := by
  obtain ⟨L,S,a,rfl⟩ := grouped_test.mp k
  letI := L
  have b := from_regional a
  by_cases g : Ample X
  · rw [Forced,Certain,implies g b,implication g a,implication g a,
      and_iff_right ((Blocks.nonempty b).mpr g.wide_top)]
    exact ⟨fun p => p.elim Or.inl fun l => (eq_or_ne x y).imp_right
      (fun n => ⟨l,fun t => n (le_antisymm l t)⟩),fun p => p.imp_right And.left⟩
  have s : Implies (ungroup (answers '' S)) x y ↔
      x = y ∨ Absent (ungroup (answers '' S)) x := by
    refine ⟨?_,fun t => t.imp_right Or.inl⟩
    rintro (t|t|⟨D,_,_,_,⟨z,l⟩,_⟩)
    · exact .inl t
    · exact .inr t
    exact (g ((threshold b).mp ⟨_,z,l⟩)).elim
  rw [Forced,s,Blocks.nonempty b,Certain]
  by_cases t : Wide (⊤ : X)
  · rw [and_iff_right t,absent t b,square_comparison a ⟨g,t⟩,square_comparison a ⟨g,t⟩]
    by_cases m : x = ⊥
    · subst x
      by_cases l : y = ⊥
      · subst y; simp
      simp [l]
    simp [m]
  simp only [t,false_and,or_false,trivial_comparison a (trivial_iff.mpr t),not_true_eq_false,
    and_false]

theorem forced_order (k : grouped A) :
    Forced (ungroup A) x y ↔ ∀ L, Interprets A L → comparison L x y :=
  (forced_iff k).trans (certain_order k)

#print axioms forced_iff
#print axioms forced_order

end Tables

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
