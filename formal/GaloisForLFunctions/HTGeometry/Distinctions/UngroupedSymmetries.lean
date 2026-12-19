import GaloisForLFunctions.HTGeometry.Distinctions.EquivalenceOfGrouping

/-!
# The exact cost of deleting the observation identifiers

All relabellings that preserve the ungrouped nontrivial
classes preserve the original partition family. The tiny
systems are covered by detecting a nonempty block family
and the unique absent item.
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

variable {S : Set (Loss B)} {F : Set (Loss C)} {e : B ≃ C} {L : Set (Set C)}

theorem nonempty (k : Between H) : H.Nonempty ↔ Wide (⊤ : B) := by
  refine ⟨fun t => ?_,fun h => ⟨_,k.full h⟩⟩
  obtain ⟨D,l⟩ := t
  obtain ⟨x,i,y,j,n⟩ := (k.2 l).1
  obtain ⟨u,g⟩ := k.loss l i
  rw [g] at j
  exact wide.mp fun z => n.symm (show y = x from by
    have p := le_bot_iff.mp ((forget_top u).trans z.le)
    rw [p] at j
    exact j)

theorem Carries.wide (k : Carries e H L) (a : Between H) (b : Between L)
    (h : Wide (⊤ : B)) : Wide (⊤ : C) := by
  obtain ⟨D,t⟩ := (nonempty a).mpr h
  exact (nonempty b).mp ⟨_,(k D).mpr t⟩

theorem Carries.zero (k : Carries e H L) (a : Between H) (b : Between L)
    (h : Wide (⊤ : B)) : e ⊥ = ⊥ := by
  apply (absent (k.wide a b h) b).mp
  intro D m n
  exact a.nonzero ((k.symm D).mpr m) (x := ⊥) (by rw [e.image_symm_eq_preimage]; exact n) rfl

theorem no_cost (a : Answers.regional S) (b : Answers.regional F) :
    Carries e (spread S) (spread F) ↔ Preserves e (answers '' S) (answers '' F) := by
  by_cases h : Ample B
  · exact same_ample h a b
  refine ⟨fun k => (exceptions h a b).mpr ?_,ungrouped⟩
  have i := from_regional a
  have j := from_regional b
  by_cases d : Wide (⊤ : B)
  · exact .inr ⟨⟨h,d⟩,⟨mt (k.symm.ample j i) h,k.wide i j d⟩,k.zero i j d⟩
  exact .inl ⟨trivial_iff.mpr d,trivial_iff.mpr (mt (k.symm.wide j i) d)⟩

theorem intervals_order (h : Ample B) :
    Carries e (intervals B) (intervals C) ↔ ∀ x y, e x ≤ e y ↔ x ≤ y := by
  rw [← classes,← classes C]
  exact (no_cost regions_only regions_only).trans (automatic_basic h)

theorem all_order (h : Ample B) :
    Carries e (ungroup (all B)) (ungroup (all C)) ↔ ∀ x y, e x ≤ e y ↔ x ≤ y :=
  (no_cost all_regional all_regional).trans (automatic h)

#print axioms nonempty
#print axioms Carries.wide
#print axioms Carries.zero
#print axioms no_cost
#print axioms intervals_order
#print axioms all_order

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
