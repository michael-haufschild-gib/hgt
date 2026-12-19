import GaloisForLFunctions.HTGeometry.Distinctions.CanonicalTestIndex

/-!
# All changes of profile order preserve the observations

The order of profiles and the table form equivalent descriptions
of the same systems and exactly the same admissible maps.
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

theorem Pass.order_carries (a : Pass H) (b : Pass J)
    (p : ∀ x y, Entails H x y ↔ Entails J (v x) (v y)) : Blocks.Carries v H J := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp a
  obtain ⟨C,j,g,l⟩ := (unary_recognition J).mp b
  let z := e.symm.trans (v.trans g)
  have t : ∀ r s, z r ≤ z s ↔ r ≤ s := by
    intro r s
    obtain ⟨x,rfl⟩ := e.surjective r
    obtain ⟨y,rfl⟩ := e.surjective s
    simp only [z,Equiv.trans_apply,e.symm_apply_apply]
    rw [← read_order k,← read_order l,p]
  let q := z.toOrderIso (fun _ _ m => (t _ _).mpr m) (fun r s m =>
    (t _ _).mp (by rw [z.apply_symm_apply,z.apply_symm_apply]; exact m))
  have m : Preserves (family B) (family C) z :=
    (precisely z).mpr ⟨q,fun _ => rfl,fun _ h => OrderIso.ext (funext h)⟩
  have z1 := compose (compose (carry k) m) (carry l.symm)
  have g1 : g.symm ∘ (z ∘ e) = v := by
    funext x
    simp only [Function.comp_apply,z,Equiv.trans_apply,e.symm_apply_apply,g.symm_apply_apply]
  rw [g1] at z1
  obtain ⟨y,⟨c,d⟩,_⟩ := (classification a b).mp z1
  exact (show y = v from Equiv.ext fun x => congrFun c x) ▸ d

theorem Pass.maps (a : Pass H) (b : Pass J) (f : X → Y) :
    Preserves H J f ↔ Function.Bijective f ∧
      ∀ x y, Entails H x y ↔ Entails J (f x) (f y) := by
  constructor
  · intro k
    obtain ⟨z,⟨rfl,t⟩,_⟩ := (classification a b).mp k
    exact ⟨z.bijective,fun x y => (profiles t x y).symm⟩
  rintro ⟨m,k⟩
  exact carry (a.order_carries (v := Equiv.ofBijective f m) b k)

theorem ProfileOrder.functions (a : ProfileOrder R) (b : ProfileOrder S) (f : X → Y) :
    Preserves (generate R) (generate S) f ↔
      Function.Bijective f ∧ ∀ x y, R x y ↔ S (f x) (f y) := by
  rw [a.recovers.1.maps b.recovers.1,a.recovers.2,b.recovers.2]

#print axioms Pass.order_carries
#print axioms Pass.maps
#print axioms ProfileOrder.functions

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
