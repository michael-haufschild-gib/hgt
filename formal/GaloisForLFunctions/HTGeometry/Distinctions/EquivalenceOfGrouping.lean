import GaloisForLFunctions.HTGeometry.Distinctions.RegroupingBlocks
import GaloisForLFunctions.HTGeometry.Distinctions.ExceptionalTables

/-!
# Recovering all the observations from a permutation of blocks

Among systems containing regional tests, a relabelling of
the underlying items preserves the family of all nontrivial
blocks exactly when it preserves the entire set of answer
partitions. Here there are at least three disjoint nonzero parts.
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

theorem Carries.ample (k : Carries e H L) (a : Between H) (b : Between L)
    (h : Ample B) : Ample C := by
  obtain ⟨x,y,t⟩ := (threshold a).mpr h
  exact (threshold b).mp ⟨_,_,k.linked t⟩

theorem Carries.order (k : Carries e H L) (a : Between H) (b : Between L)
    (h : Ample B) (x y : B) : e x ≤ e y ↔ x ≤ y := by
  rw [← Blocks.implies h a,← Blocks.implies (k.ample a b h) b,k.natural]

theorem carried_class (e : X ≃ Y) (R : Setoid X) (x : X) :
    e '' {y | R y x} = {z | shift e R z (e x)} := by
  ext z
  obtain ⟨y,rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image,Set.mem_setOf_eq,Set.mem_setOf_eq,shifted]

theorem on_classes {A : Set (Setoid X)} {G : Set (Setoid Y)} {j : X ≃ Y}
    (p : Preserves j A G) {M : Set X} (t : M ∈ ungroup A) : j '' M ∈ ungroup G := by
  obtain ⟨n,R,b,x,rfl⟩ := t
  exact ⟨n.image j.injective,_,(p R).mpr b,j x,carried_class j R x⟩

theorem ungrouped {A : Set (Setoid X)} {G : Set (Setoid Y)} {j : X ≃ Y}
    (p : Preserves j A G) : Carries j (ungroup A) (ungroup G) :=
  fun M => ⟨fun h => by simpa only [j.symm_image_image] using on_classes p.symm h,on_classes p⟩

theorem carried_truth (t : ∀ x y, e x ≤ e y ↔ x ≤ y) (u : Loss B) :
    e '' Feasible.full u = Feasible.full (liftOrder (ordered e t) u) := by
  have g : e ⊤ = ⊤ := (ordered e t).map_top
  rw [Feasible.truth,carried_class,g,shift_loss t,Feasible.truth]

theorem has_identity (a : Answers.regional S) : (⊥ : Loss B) ∈ S := by
  have n : forget (⊥ : B) = ⊥ := forget_zero.mpr fun p => p.1 rfl
  exact n ▸ a ⊥

theorem Carries.member (k : Carries e (spread S) (spread F))
    (a : Answers.regional S) (b : Answers.regional F) (t : ∀ x y, e x ≤ e y ↔ x ≤ y)
    (u : Loss B) : liftOrder (ordered e t) u ∈ F ↔ u ∈ S := by
  by_cases n : u = ⊥
  · rw [n,OrderIso.map_bot]
    exact iff_of_true (has_identity b) (has_identity a)
  have m : liftOrder (ordered e t) u ≠ ⊥ := by
    rw [← (liftOrder (ordered e t)).map_bot,Ne,(liftOrder (ordered e t)).injective.eq_iff]
    exact n
  have p := k (Feasible.full u)
  rwa [carried_truth t,reported,reported,and_iff_left n,and_iff_left m] at p

theorem same_ample (h : Ample B) (a : Answers.regional S) (b : Answers.regional F) :
    Carries e (spread S) (spread F) ↔ Preserves e (answers '' S) (answers '' F) := by
  refine ⟨fun k R => ?_,ungrouped⟩
  have t := k.order (from_regional a) (from_regional b) h
  constructor
  · rintro ⟨v,l,g⟩
    obtain ⟨u,rfl⟩ := (liftOrder (ordered e t)).surjective v
    exact ⟨u,(k.member a b t u).mp l,(shift e).injective ((shift_loss t u).trans g)⟩
  rintro ⟨u,l,rfl⟩
  exact ⟨_,(k.member a b t u).mpr l,(shift_loss t u).symm⟩

#print axioms Carries.ample
#print axioms Carries.order
#print axioms ungrouped
#print axioms carried_truth
#print axioms Carries.member
#print axioms same_ample

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
