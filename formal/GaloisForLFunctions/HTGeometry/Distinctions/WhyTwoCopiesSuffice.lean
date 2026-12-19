import GaloisForLFunctions.HTGeometry.Distinctions.WhichActionsAreUnary

/-!
# Duplicating a faithful probe removes all ambiguity

Suppose a transformation is known from the image of one
item. One question can check the images of two inputs if
they belong to different copies. Testing against the faithful
item in the other copy forces the entire function.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

namespace Views

variable {Z : Type*} {F : Bool × X → Bool × X}

def Determines (M : Set (X → X)) (x : X) :=
  ∀ f ∈ M, ∀ g ∈ M, f x = g x → f = g

def double (f : X → X) (p : Bool × X) := (p.1,f p.2)

def twice (M : Set (X → X)) := double '' M

theorem twice_closed (m : Closed M) : Closed (twice M) := by
  refine ⟨⟨id,m.1,rfl⟩,?_⟩
  rintro _ ⟨f,a,rfl⟩ _ ⟨g,b,rfl⟩
  exact ⟨_,m.2 _ a _ b,rfl⟩

theorem stays (h : F ∈ closure (twice M)) (p : Bool × X) : (F p).1 = p.1 := by
  obtain ⟨_,⟨_,_,rfl⟩,e⟩ := every_test h p
  exact (congrArg Prod.fst e).trans rfl

theorem together (h : F ∈ closure (twice M)) (x y : X) :
    ∃ f ∈ M, F (false,x) = (false,f x) ∧ F (true,y) = (true,f y) := by
  obtain ⟨_,⟨f,m,rfl⟩,l⟩ := same_questions.mp h {F (false,x),F (true,y)}
  have a := (l (false,x)).mp (.inl rfl)
  have b := (l (true,y)).mp (.inr rfl)
  have d : double f (false,x) ≠ F (true,y) :=
    fun e => nomatch (congrArg Prod.fst e).trans (stays h _)
  have n : double f (true,y) ≠ F (false,x) :=
    fun e => nomatch (congrArg Prod.fst e).trans (stays h _)
  exact ⟨f,m,((show _ = _ ∨ _ = _ from a).resolve_right d).symm,
    ((show _ = _ ∨ _ = _ from b).resolve_left n).symm⟩

theorem Determines.twice (d : Determines M x) : Complete (twice M) := by
  intro F h
  obtain ⟨f,m,a,b⟩ := together h x x
  refine ⟨f,m,funext ?_⟩
  rintro (⟨_|_,y⟩)
  · obtain ⟨g,n,k,l⟩ := together h y x
    have e := d _ n _ m (congrArg Prod.snd (l.symm.trans b))
    rw [← e]
    exact k.symm
  obtain ⟨g,n,k,l⟩ := together h x y
  have e := d _ n _ m (congrArg Prod.snd (k.symm.trans a))
  rw [← e]
  exact l.symm

theorem left_action (G : Type*) [Monoid G] : Determines (translations G) 1 := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
  have l : a * 1 = b * 1 := e
  rw [mul_one,mul_one] at l
  rw [l]

theorem all_monoids (G : Type*) [Monoid G] :
    ∃ K : Set (Set (Room (Bool × G))), Separates K ∧
      Models Sum.inl K (twice (translations G)) :=
  (realizable _).mpr ⟨twice_closed (mult_closed _),(left_action G).twice⟩

#print axioms twice_closed
#print axioms stays
#print axioms together
#print axioms Determines.twice
#print axioms left_action
#print axioms all_monoids

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
