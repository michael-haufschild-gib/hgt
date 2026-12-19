import GaloisForLFunctions.HTGeometry.Distinctions.AllSparseMaps
import GaloisForLFunctions.HTGeometry.Distinctions.ChangesOfProfileOrder

/-!
# Recovering the least family from the maximal profiles

For each maximal profile take the set of items which fail
to imply it. This operation is intrinsic to unary predicates.
On a regional system it gives the membership tests of atoms.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Recognition

open Readings Readings.Incidence Readings.Incidence.Changes

variable {B : Type*} [BooleanAlgebra B] {H : Set (Set X)} {e : X ≃ Item B}

variable {J : Set (Set Y)} {D P : Set X} {v : X ≃ Y} {φ ψ ξ : X → X}

open Bases

def boundary (H : Set (Set X)) : Set (Set X) :=
  {D | ∃ x, MaximalAnswer H x ∧ D = {y | ¬ Entails H y x}}

theorem boundary_respects (k : Blocks.Carries v H J) :
    Blocks.Carries v (boundary H) (boundary J) := by
  have named (x : X) : v '' {y | ¬ Entails H y x} = {z | ¬ Entails J z (v x)} := by
    ext z
    obtain ⟨y,rfl⟩ := v.surjective z
    rw [v.injective.mem_set_image,Set.mem_setOf_eq,Set.mem_setOf_eq,profiles k]
  intro D
  constructor
  · rintro ⟨z,m,p⟩
    obtain ⟨x,rfl⟩ := v.surjective z
    exact ⟨x,(max_change k x).mp m,v.injective.image_injective (p.trans (named x).symm)⟩
  rintro ⟨x,m,rfl⟩
  exact ⟨_,(max_change k x).mpr m,named x⟩

theorem boundary_model (h : Ample B) :
    boundary (family B) = basic B := by
  ext D
  constructor
  · rintro ⟨i,k,rfl⟩
    have p := maximal.mp k
    refine ⟨⟨_,p⟩,Set.ext fun j => ?_⟩
    rw [Set.mem_setOf_eq,family,(erasures B).order]
    change i.valᶜ ≤ j.val ↔ ¬j.val ≤ i.val
    rw [atom_membership p,compl_compl]
  rintro ⟨p,rfl⟩
  refine ⟨_,missing_max h p.property,Set.ext fun j => ?_⟩
  rw [Set.mem_setOf_eq,family,(erasures B).order]
  exact atom_membership p.property

theorem boundary_order (h : Ample B) :
    Entails (basic B) = Entails (family B) ↔ IsAtomic B := by
  rw [← singles_iff h]
  constructor
  · intro p i j t
    rw [← basic_eq h,p] at t
    exact (erasures B).order.mp t
  intro k
  funext i j
  rw [basic_eq h]
  exact propext (k.order.trans (erasures B).order.symm)

theorem same_profiles (a : Blocks.Carries v H J) {H' : Set (Set X)} {J' : Set (Set Y)}
    (b : Blocks.Carries v H' J') :
    Entails H = Entails H' ↔ Entails J = Entails J' := by
  constructor
  · intro k
    funext r s
    obtain ⟨x,rfl⟩ := v.surjective r
    obtain ⟨y,rfl⟩ := v.surjective s
    exact propext ((profiles a _ _).trans (by rw [k]; exact (profiles b x y).symm))
  intro k
  funext x y
  exact propext ((profiles a x y).symm.trans (by rw [k]; exact profiles b _ _))

#print axioms boundary_respects
#print axioms boundary_model
#print axioms boundary_order
#print axioms same_profiles

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
