import GaloisForLFunctions.HTGeometry.Distinctions.SeparationProfiles

/-!
# Distributivity from separation alone

The triple condition that all common refinements are null
is symmetric in the three entries. Rotating it gives an
adjunction and therefore distribution over alternatives.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Test

variable (h : Test R)

def join (x y : X) := h.opposite (h.meet (h.opposite x) (h.opposite y))

theorem above (x y z : X) : R (h.join x y) z ↔ R x z ∧ R y z := by
  rw [← h.dual,join,h.twice,h.below,h.dual,h.dual]

theorem first (x y : X) : R x (h.join x y) :=
  ((h.above x y _).mp (h.refl _)).1

theorem second (x y : X) : R y (h.join x y) :=
  ((h.above x y _).mp (h.refl _)).2

theorem rotate (x y z : X) :
    Separate R z (h.meet x y) ↔ Separate R y (h.meet x z) := by
  constructor
  · intro t a b c
    obtain ⟨l,r⟩ := (h.below _ _ _).mp c
    exact t a r ((h.below _ _ _).mpr ⟨l,b⟩)
  intro t a b c
  obtain ⟨l,r⟩ := (h.below _ _ _).mp c
  exact t a r ((h.below _ _ _).mpr ⟨l,b⟩)

theorem adjunction (x y z : X) :
    R (h.meet x y) z ↔ R y (h.opposite (h.meet x (h.opposite z))) := by
  rw [← h.dual (y := h.meet x y),h.profile,h.profile,h.rotate]

theorem dist (x y z w : X) : R (h.meet x (h.join y z)) w ↔
    R (h.meet x y) w ∧ R (h.meet x z) w := by
  rw [h.adjunction,h.above,h.adjunction x y,h.adjunction x z]

theorem distributivity (x y z : X) :
    R (h.meet (h.join x y) (h.join x z)) (h.join x (h.meet y z)) := by
  apply (h.dist _ _ _ _).mpr
  refine ⟨h.trans (h.right _ _) (h.first _ _),?_⟩
  have v (a b : X) : R (h.meet a b) (h.meet b a) :=
    (h.below _ _ _).mpr ⟨h.right _ _,h.left _ _⟩
  exact h.trans (v _ _) ((h.dist _ _ _ _).mpr
    ⟨h.trans (h.right _ _) (h.first _ _),h.trans (v _ _) (h.second _ _)⟩)

theorem orthogonal (x : X) : Null R (h.meet x (h.opposite x)) :=
  (h.profile _ _).mp (h.refl _) _ (h.right _ _) (h.left _ _)

theorem exhaustive (x : X) : R h.one (h.join x (h.opposite x)) :=
  h.contra (h.orthogonal (h.opposite x) h.zero)

/-- All operations are constructed from witnesses to comparisons. -/
@[implicit_reducible] def logic : BooleanAlgebra X where
  le := R
  le_refl := h.refl
  le_trans := fun _ _ _ => h.trans
  le_antisymm := fun _ _ => h.ant
  sup := h.join
  le_sup_left := h.first
  le_sup_right := h.second
  sup_le := fun _ _ _ a b => (h.above _ _ _).mpr ⟨a,b⟩
  inf := h.meet
  inf_le_left := h.left
  inf_le_right := h.right
  le_inf := fun _ _ _ a b => (h.below _ _ _).mpr ⟨a,b⟩
  le_sup_inf := h.distributivity
  compl := h.opposite
  top := h.one
  bot := h.zero
  inf_compl_le_bot := fun x => h.orthogonal x h.zero
  top_le_sup_compl := h.exhaustive
  le_top := h.greatest
  bot_le := h.least
  sdiff_eq := fun _ _ => rfl
  himp_eq := fun _ _ => rfl

end Test

#print axioms Test.above
#print axioms Test.adjunction
#print axioms Test.dist
#print axioms Test.distributivity
#print axioms Test.exhaustive
#print axioms Test.logic

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
