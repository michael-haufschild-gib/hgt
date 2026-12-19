import GaloisForLFunctions.HTGeometry.Distinctions.QuestionAddition
import GaloisForLFunctions.HTGeometry.Distinctions.OrderSymmetry

/-!
# Which maps of observation orders respect addition?

The only obstruction is a comparison whose threshold is a nontrivial
loss larger than one atom. This can occur only for a two-class output.
The exceptional four-class map preserves addition.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Maps

open Records Laws

variable {X Y : Type*} {F : Setoid Y → Setoid X}

def Additive (F : Setoid Y → Setoid X) :=
  ∀ (p q : Bit Y) x y, F (p + q).obs x y ↔ (F p.obs x y ↔ F q.obs x y)

theorem comparison_kernel (h : Lawful F) :
    Additive F ↔ ∀ x y, Character (coarser (threshold F x y)) := by
  constructor
  · intro m x y S T
    have a := m (Bit.cut S) (Bit.cut T) x y
    rw [Bit.add_cut] at a
    rw [← h.at_cut,← h.at_cut,← h.at_cut]
    exact a
  intro m p q x y
  obtain ⟨S,rfl⟩ := p.covers
  obtain ⟨T,rfl⟩ := q.covers
  rw [Bit.add_cut]
  change F (questionOf _) _ _ ↔ (F (questionOf _) _ _ ↔ F (questionOf _) _ _)
  rw [h.at_cut,h.at_cut,h.at_cut]
  exact m x y _ _

theorem coarser_character {r : Setoid Y} :
    Character (coarser r) ↔ r = ⊥ ∨ IsAtom r := by
  refine ⟨fun k => or_iff_not_imp_left.mpr fun n => single_loss k n,?_⟩
  rintro (rfl|i)
  · exact fun _ _ => iff_of_true (show (⊥ : Setoid Y) ≤ _ from bot_le)
      (iff_of_true (show (⊥ : Setoid Y) ≤ _ from bot_le)
        (show (⊥ : Setoid Y) ≤ _ from bot_le))
  obtain ⟨d,rfl⟩ := atom_iff.mp i
  apply slot_induction (P := fun d => Character (coarser (collapse d))) _ d
  intro a b n S T
  simp only [coarser,Set.mem_setOf_eq,collapse_le,asks,mem_toggle]
  tauto

theorem additive_iff (h : Lawful F) :
    Additive F ↔ ∀ x y, threshold F x y = ⊥ ∨ IsAtom (threshold F x y) := by
  rw [comparison_kernel h]
  exact forall_congr' fun _ => forall_congr' fun _ => coarser_character

theorem high_additive (h : Lawful F) (m : ¬Narrow (F ⊥)) : Additive F := by
  rw [additive_iff h]
  intro x y
  by_cases i : F ⊥ x y
  · exact .inl (le_bot_iff.mp ((h.1.comparison _ _ _).mp i))
  exact .inr (h.atomic m i)

theorem step_additive (p : Setoid Y) {q : Setoid X} (n : Narrow q) :
    Additive (step p q) ↔ q = ⊤ ∨ p = ⊥ ∨ IsAtom p := by
  have h := lawful_step p n
  have test (x y : X) (t : ¬q x y) : threshold (step p q) x y = p := by
    have w (r : Setoid Y) : threshold (step p q) x y ≤ r ↔ p ≤ r := by
      rw [← h.1.comparison,step_at,or_iff_left t]
    exact le_antisymm ((w _).mpr le_rfl) ((w _).mp le_rfl)
  rw [additive_iff h]
  constructor
  · intro k
    apply or_iff_not_imp_left.mpr
    intro m
    obtain ⟨x,y,i⟩ := visible.mp m
    exact test x y i ▸ k x y
  intro k x y
  by_cases l : q x y
  · exact .inl (le_bot_iff.mp ((h.1.comparison _ _ _).mp
      ((step_at _ _ _ _ _).mpr (.inr l))))
  rw [test x y l]
  exact k.resolve_left fun i => l (silent_iff_top.mp i _ _)

theorem additive_reindex (f : X ≃ Y) : Additive (reindex f) :=
  fun _ _ _ _ => Iff.rfl

def Additive.linear (h : Additive F) (w : Lawful F) : Bit Y →+ Bit X where
  toFun p := ⟨_,w.2 _ p.small⟩
  map_zero' := Bit.ext fun _ _ => by
    change F ⊤ _ _ ↔ _
    rw [w.1.comparison]; exact iff_of_true le_top trivial
  map_add' p q := Bit.ext (h p q)

theorem Exceptional.additive {v : X → Set Y} (h : Exceptional v) : Additive (model v) :=
  high_additive h.frame.lawful h.wide

#print axioms comparison_kernel
#print axioms coarser_character
#print axioms additive_iff
#print axioms high_additive
#print axioms step_additive
#print axioms Additive.linear
#print axioms Exceptional.additive

end Observations.Maps

end GaloisForLFunctions.HTGeometry.Distinctions
