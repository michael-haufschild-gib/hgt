import GaloisForLFunctions.HTGeometry.Distinctions.KeptStatements

/-!
# Recognition by common refinements

Start with a preorder. A refinement is null when it refines
everything. Two items are separate when all their common
refinements are null. Ask whether each separation profile is
principal and whether these profiles distinguish the items.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

def Null (R : X → X → Prop) (x : X) := ∀ y, R x y

def Separate (R : X → X → Prop) (x y : X) :=
  ∀ z, R z x → R z y → Null R z

def Common (R : X → X → Prop) (x y w : X) :=
  ∀ z, R z w ↔ R z x ∧ R z y

/-- All checks quantify only over labels and their comparisons. -/
structure Test (R : X → X → Prop) : Prop where
  inhabited : Nonempty X
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  common : ∀ x y, ∃ w, Common R x y w
  principal : ∀ x, ∃ w, ∀ z, R z w ↔ Separate R z x
  separates : ∀ x y, (∀ z, Separate R z x ↔ Separate R z y) → x = y

theorem symmetry : Separate R x y ↔ Separate R y x :=
  ⟨fun k z a b => k z b a,fun k z a b => k z b a⟩

namespace Test

variable (h : Test R)

include h in
theorem ant (a : R x y) (b : R y x) : x = y :=
  h.separates x y (fun _ =>
    ⟨fun t _ i j => t _ i (h.trans j b),fun t _ i j => t _ i (h.trans j a)⟩)

def meet (x y : X) := (h.common x y).choose

theorem below (x y z : X) : R z (h.meet x y) ↔ R z x ∧ R z y :=
  (h.common x y).choose_spec z

theorem left (x y : X) : R (h.meet x y) x :=
  ((h.below x y _).mp (h.refl _)).1

theorem right (x y : X) : R (h.meet x y) y :=
  ((h.below x y _).mp (h.refl _)).2

def opposite (x : X) := (h.principal x).choose

theorem profile (x y : X) : R y (h.opposite x) ↔ Separate R y x :=
  (h.principal x).choose_spec y

theorem reciprocal : R x (h.opposite y) ↔ R y (h.opposite x) :=
  (h.profile _ _).trans (symmetry.trans (h.profile _ _).symm)

theorem contra (a : R x y) : R (h.opposite y) (h.opposite x) :=
  (h.profile _ _).mpr fun _ i j => (h.profile _ _).mp (h.refl _) _ i (h.trans j a)

theorem injective : Function.Injective h.opposite := by
  intro x y a
  apply h.separates
  intro z
  rw [← h.profile,← h.profile,a]

theorem twice (x : X) : h.opposite (h.opposite x) = x := by
  have a (y : X) : R y (h.opposite (h.opposite y)) := h.reciprocal.mpr (h.refl _)
  exact h.injective (h.ant (h.contra (a x)) (a _))

theorem dual : R (h.opposite x) (h.opposite y) ↔ R y x := by
  refine ⟨fun a => ?_,h.contra⟩
  have k := h.contra a
  rwa [h.twice,h.twice] at k

def zero := h.meet h.inhabited.some (h.opposite h.inhabited.some)

theorem least (x : X) : R h.zero x :=
  (h.profile _ _).mp (h.refl _) _ (h.right _ _) (h.left _ _) x

def one := h.opposite h.zero

theorem greatest (x : X) : R x h.one := h.reciprocal.mpr (h.least _)

end Test

#print axioms Test.ant
#print axioms Test.below
#print axioms Test.profile
#print axioms Test.contra
#print axioms Test.twice
#print axioms Test.least
#print axioms Test.greatest

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
