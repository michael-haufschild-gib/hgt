import GaloisForLFunctions.HTGeometry.Distinctions.TruthDeterminesTheLogic

/-!
# The possible and the certain comparisons

The order of cones is the union of the actual orders.
Keep its strict part and equality to get their intersection.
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

def Certain (A : Set (Setoid X)) (x y : X) :=
  x = y ∨ Entails A x y ∧ ¬Entails A y x

theorem tied (k : grouped A) (l : Entails A x y) (m : Entails A y x) (n : x ≠ y) :
    Highest A y := by
  obtain ⟨L,S,a,rfl⟩ := grouped_test.mp k
  exact tied_above a l m n

theorem possible_order (k : grouped A) :
    Entails A x y ↔ ∃ L, Interprets A L ∧ comparison L x y := by
  obtain ⟨L,h⟩ := has_interpretation.mp k
  constructor
  · intro l
    by_cases b : x = y ∨ ¬Entails A y x
    · exact ⟨_,h,by rw [h.order]; exact ⟨l,b.imp_right Or.inr⟩⟩
    obtain ⟨n,m⟩ := not_or.mp b
    obtain ⟨M,a,t⟩ := h.promote (tied k l (not_not.mp m) n)
    exact ⟨_,a,by rw [a.order,t]; exact ⟨l,.inr (.inl rfl)⟩⟩
  rintro ⟨M,a,t⟩
  rw [a.order] at t
  exact t.1

theorem certain_order (k : grouped A) :
    Certain A x y ↔ ∀ L, Interprets A L → comparison L x y := by
  constructor
  · intro b L h
    rw [h.order]
    rcases b with rfl|⟨l,n⟩
    · exact ⟨fun _ _ t => t,.inl rfl⟩
    exact ⟨l,.inr (.inr n)⟩
  intro m
  rcases eq_or_ne x y with e|n
  · exact .inl e
  obtain ⟨L,h⟩ := has_interpretation.mp k
  refine .inr ⟨(possible_order k).mpr ⟨L,h,m L h⟩,fun g => ?_⟩
  obtain ⟨M,a,t⟩ := (possible_order k).mp g
  letI := M
  exact n (le_antisymm (show x ≤ y from m _ a) t)

def choices (k : grouped A) :
    {L : BooleanAlgebra X // Interprets A L} ≃ {t : X // Highest A t} :=
  Equiv.ofBijective (fun L => ⟨truth L.val,L.property.highest⟩)
    ⟨fun L M e => Subtype.ext (L.property.unique M.property (congrArg Subtype.val e)),
     fun t => by
       obtain ⟨L,⟨h,e⟩,_⟩ := (truth_parametrizes k).mp t.property
       exact ⟨⟨_,h⟩,Subtype.ext e⟩⟩

#print axioms tied
#print axioms possible_order
#print axioms certain_order
#print axioms choices

end Tables

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
