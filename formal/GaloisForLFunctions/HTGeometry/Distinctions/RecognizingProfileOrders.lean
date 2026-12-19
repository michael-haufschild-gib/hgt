import GaloisForLFunctions.HTGeometry.Distinctions.RestoringTheLabels

/-!
# Recognition of an abstract order of items

If the enlarged relation passes the separation test and each
given label has a proper nonzero part, its logic recovers the
given labels as exactly the proper divisible elements.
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

open Label

theorem ProfileOrder.realized (p : ProfileOrder R) :
    ∃ (_ : BooleanAlgebra (Label R)) (e : X ≃ Item (Label R)) (l : Label R ≃ Label R),
      Realizes R e l := by
  letI := p.1.logic
  have b : (bottom : Label R) = ⊥ := bot_unique (bottom_label _)
  have t : (top : Label R) = ⊤ := top_unique (le_top_label _)
  have atom (m : Maxima R) : IsAtom (extra m) := by
    refine ⟨(by rw [← b]; intro e; cases e),?_⟩
    intro x l
    have k : le x (extra m) := l.le
    cases x with
    | bottom => exact b
    | top => exact False.elim k
    | given y => exact False.elim k
    | extra n => exact (l.ne (congrArg extra (show n = m from k))).elim
  have w (x : X) : Wide (given (R := R) x) := by
    have g : given (R := R) x ≠ ⊥ := by rw [← b]; intro e; cases e
    obtain ⟨y,d,l,n⟩ := p.2 x
    exact ⟨g,fun a => d ((a.2 y (lt_of_le_of_ne l n)).trans b.symm)⟩
  let f : X → Item (Label R) := fun x => ⟨_,w x,by rw [← t]; intro e; cases e⟩
  have m : Function.Bijective f := by
    constructor
    · intro x y k
      exact given.inj (congrArg Subtype.val k)
    rintro ⟨i,a,n⟩
    cases i with
    | bottom => exact (a.1 b).elim
    | top => exact (n t).elim
    | given x => exact ⟨x,rfl⟩
    | extra j => exact (a.2 (atom j)).elim
  exact ⟨p.1.logic,Equiv.ofBijective f m,Equiv.refl _,fun _ _ => Iff.rfl,b,t,fun _ => rfl⟩

universe u

theorem order_recognition {X : Type u} {R : X → X → Prop} (n : Nonempty X) :
    ProfileOrder R ↔ ∃ (B : Type u) (_ : BooleanAlgebra B) (e : X ≃ Item B), Fits R e := by
  constructor
  · intro p
    obtain ⟨b,g,l,k⟩ := p.realized
    exact ⟨_,b,g,k.order⟩
  rintro ⟨B,b,e,k⟩
  have h := k.realizes (inhabited.mp (n.map e))
  exact ⟨h.test,h.ample⟩

#print axioms ProfileOrder.realized
#print axioms order_recognition

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
