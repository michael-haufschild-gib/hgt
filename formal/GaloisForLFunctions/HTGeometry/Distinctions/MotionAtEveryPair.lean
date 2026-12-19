import GaloisForLFunctions.HTGeometry.Distinctions.TransportOfFirstFunctions

/-!
# Every pair arises and determines a unique first motion

A minimal original predicate consists of two maximal profiles.
Conversely every two distinct maximal profiles give a predicate.
The maximal profiles changed by a first motion pick out that
predicate uniquely in both directions.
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

theorem first_preserved (k : Blocks.Carries v H J) (m : First H P) :
    First J (v '' P) := by
  refine ⟨(k _).mpr m.1,fun D t n => ?_⟩
  have l := Set.image_mono (f := v.symm) n
  rw [v.symm_image_image] at l
  have r := Set.image_mono (f := v) (m.2 _ ((k.symm _).mpr t) l)
  rwa [v.image_symm_image] at r

theorem first_at (k : Blocks.Carries v H J) : First J (v '' P) ↔ First H P := by
  refine ⟨fun m => ?_,first_preserved k⟩
  have z := first_preserved k.symm m
  rwa [v.symm_image_image] at z

theorem first_pair {i j : Item B} (a : MaximalAnswer (family B) i)
    (b : MaximalAnswer (family B) j) (d : i ≠ j) :
    First (family B) {i,j} := by
  have h : Ample B := ⟨_,i.property⟩
  have p := maximal.mp a
  have q := maximal.mp b
  have m : i.valᶜ ≠ j.valᶜ := fun e => d (Subtype.ext (compl_inj_iff.mp e))
  apply (first_reading h).mpr
  refine ⟨_,Loss.pair_loss p q m,?_⟩
  rw [reading_pair h p q m,show missing h p = i from Subtype.ext (compl_compl _),
    show missing h q = j from Subtype.ext (compl_compl _)]

theorem first_in_model {A : Set (Item B)} :
    First (family B) A ↔ ∃! f, FirstMove (family B) f ∧ ends (family B) f = A := by
  constructor
  · intro p
    obtain ⟨f,k,t⟩ := forced_change p
    have h := ample_of_move k.2
    obtain ⟨u,b,rfl⟩ := (first_reading h).mp p
    have a := Loss.elementary_binary b
    have v := (first_local h b a).mp k
    refine ⟨f,⟨(first_move h).mpr ⟨u,a,b,v⟩,by rw [v,ends_eq b]⟩,fun g r => t g ?_⟩
    exact r.2 ▸ r.1.predicate.2
  rintro ⟨f,⟨m,rfl⟩,_⟩
  exact m.predicate.1

theorem Pass.first (h : Pass H) :
    First H P ↔ ∃! f, FirstMove H f ∧ ends H f = P := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  rw [← first_at k,first_in_model]
  constructor
  · rintro ⟨s,⟨m,r⟩,t⟩
    have a := ends_change k.symm s
    rw [r,e.symm_image_image] at a
    refine ⟨_,⟨transport k.symm m,a⟩,?_⟩
    rintro g ⟨p,w⟩
    have q := t _ ⟨transport k p,by rw [ends_change k,w]⟩
    exact (undo_change e g).symm.trans (congrArg (changeNames e.symm) q)
  rintro ⟨s,⟨m,rfl⟩,t⟩
  refine ⟨_,⟨transport k m,ends_change k s⟩,?_⟩
  rintro g ⟨p,w⟩
  have q := t _ ⟨transport k.symm p,by rw [ends_change k.symm,w,e.symm_image_image]⟩
  exact (undo_change e.symm g).symm.trans (congrArg (changeNames e) q)

theorem Pass.pair (h : Pass H) (a : MaximalAnswer H x) (b : MaximalAnswer H y)
    (d : x ≠ y) : First H {x,y} := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  rw [← first_at k,Set.image_pair]
  exact first_pair ((max_change k x).mpr a) ((max_change k y).mpr b)
    (fun r => d (e.injective r))

#print axioms first_at
#print axioms first_pair
#print axioms first_in_model
#print axioms Pass.first
#print axioms Pass.pair

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
