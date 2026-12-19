import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeFromPredicates

/-!
# The order alone determines the tests

An abstract relation passing the profile-order checks has
exactly one recognized family with those implications.
The construction is an inverse to reading the order.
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

def generate (R : X → X → Prop) := Set.range (predicted R)

theorem ProfileOrder.recovers (p : ProfileOrder R) :
    Pass (generate R) ∧ Entails (generate R) = R := by
  obtain ⟨b,e,l,m⟩ := p.realized
  have h : Blocks.Carries e (generate R) (family (Label R)) := m.reports.mpr rfl
  exact ⟨necessary h,funext fun x => funext fun y =>
    propext (((read_order h) x y).trans (m.order x y).symm)⟩

theorem synthesis (R : X → X → Prop) :
    (Nonempty X → ProfileOrder R) ↔ ∃! H, Pass H ∧ Entails H = R := by
  constructor
  · intro m
    have r : Entails (generate R) = R := by
      by_cases n : Nonempty X
      · exact (m n).recovers.2
      exact funext fun x => (n ⟨x⟩).elim
    have k : Pass (generate R) := by
      refine ⟨?_,?_⟩
      · rw [r]; exact m
      rw [r]; rfl
    exact ⟨_,⟨k,r⟩,fun A p => (faithful_order p.1 k).mpr (p.2.trans r.symm)⟩
  rintro ⟨A,⟨h,rfl⟩,_⟩
  exact h.1

theorem Pass.prediction (_h : Pass H) (k : Blocks.Carries e H (family B)) (x : X) :
    e '' predicted (Entails H) x = row (e x) := by
  have j := (read_order k).realizes (show Ample B from ⟨_,(e x).property⟩)
  exact j.test_eq _

theorem Pass.distinct (h : Pass H) : Function.Injective (predicted (Entails H)) := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  intro x y p
  exact e.injective (unique_row ((h.prediction k x).symm.trans
    ((congrArg (Set.image e) p).trans (h.prediction k y))))

theorem Pass.inclusion (h : Pass H) (x y : X) :
    predicted (Entails H) x ⊆ predicted (Entails H) y ↔ Entails H x y := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  rw [← Set.image_subset_image_iff e.injective,h.prediction k,h.prediction k,row_subset,read_order k]

def Pass.index (h : Pass H) : X ≃ H :=
  Equiv.ofBijective (fun x => ⟨predicted (Entails H) x,h.2.ge (Set.mem_range_self _)⟩)
    ⟨fun _ _ z => h.distinct (congrArg Subtype.val z),by
      intro D
      obtain ⟨x,t⟩ := h.2.le D.property
      exact ⟨x,Subtype.ext t⟩⟩

theorem Pass.index_eq (h : Pass H) (x : X) :
    (h.index x).val = predicted (Entails H) x := rfl

theorem Pass.indexed (h : Pass H) (k : Blocks.Carries e H (family B)) (x : X) :
    e '' (h.index x).val = row (e x) := h.prediction k x

#print axioms ProfileOrder.recovers
#print axioms synthesis
#print axioms Pass.distinct
#print axioms Pass.inclusion
#print axioms Pass.index
#print axioms Pass.indexed

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
