import GaloisForLFunctions.HTGeometry.UniformObservations.Matchings
import GaloisForLFunctions.HTGeometry.UniformObservations.Passage

/-!
# Alternating passage and its least closed extension

A passage between different endpoint types can be traversed in reverse
by exchanging the two roles. Three alternating passages return to the
original type. The least closed extension of the observed alternatives
contains exactly the pairs from a common exclusion component.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Passage

universe u
variable {X Y E : Type u} {N : Set (Set E)}

def opposite (A : Incidence X Y) : Incidence Y X := fun y x => A x y

def corner (A B C : Incidence X Y) : Incidence X Y :=
  forced (forced A (opposite B)) C

theorem corner_iff (A B C : Incidence X Y) (x : X) (y : Y) :
    corner A B C x y ↔ ∃ a b, A x b ∧ B a b ∧ C a y := by
  simp only [corner, forced_iff, opposite]
  exact ⟨fun ⟨a, ⟨b, l, m⟩, r⟩ => ⟨a, b, l, m, r⟩,
    fun ⟨a, b, l, m, r⟩ => ⟨a, ⟨b, l, m⟩, r⟩⟩

theorem opposite_corner (A B C : Incidence X Y) :
    opposite (corner A B C) = corner (opposite C) (opposite B) (opposite A) := by
  funext y x
  apply propext
  change corner A B C x y ↔ _
  rw [corner_iff, corner_iff]
  exact ⟨fun ⟨a, b, l, m, r⟩ => ⟨b, a, r, m, l⟩,
    fun ⟨b, a, r, m, l⟩ => ⟨a, b, l, m, r⟩⟩

theorem ternary_associative (A B C D F : Incidence X Y) :
    corner (corner A B C) D F = corner A B (corner C D F) ∧
    corner (corner A B C) D F = corner A (corner D C B) F := by
  constructor
  · simp only [corner, associative]
  · change _ = forced (forced A (opposite (corner D C B))) F
    rw [opposite_corner]
    simp only [corner, associative, show opposite (opposite C) = C from rfl]

/-- A table contains every alternating consequence of its own entries. -/
def Closed (A : Incidence X Y) : Prop := ∀ ⦃x y⦄, corner A A A x y → A x y

def completion (A : Incidence X Y) : Incidence X Y :=
  fun x y => ∀ B : Incidence X Y, (∀ i j, A i j → B i j) → Closed B → B x y

theorem completion_closed (A : Incidence X Y) : Closed (completion A) := by
  intro x y h B inc cl
  obtain ⟨a, b, l, m, r⟩ := (corner_iff _ _ _ _ _).mp h
  exact cl ((corner_iff _ _ _ _ _).mpr ⟨a, b, l B inc cl, m B inc cl, r B inc cl⟩)

namespace Roles

variable (s : Roles N)

def observed : Incidence s.L s.R := fun x y => ∃ e, s.row e = x ∧ s.col e = y

theorem observed_at (e : E) : s.observed (s.row e) (s.col e) := ⟨e, rfl, rfl⟩

theorem generated {A : Incidence s.L s.R}
    (inc : ∀ e, A (s.row e) (s.col e)) (cl : Closed A) {e f : E} (h : Joined N e f) :
    A (s.row e) (s.col f) := by
  induction h with
  | refl => exact inc e
  | @tail a b _ t ih =>
    rcases (s.touch _ _).mp t with l|r
    · have last := inc b
      rw [← l] at last
      exact cl ((corner_iff _ _ _ _ _).mpr ⟨_, _, ih, inc a, last⟩)
    · rwa [← r]

/-- The rectangular completion forgets holes but cannot join different components. -/
theorem completion_iff (e f : E) :
    completion s.observed (s.row e) (s.col f) ↔ Joined N e f := by
  constructor
  · let B : Incidence s.L s.R :=
      fun x y => ∀ a b, s.row a = x → s.col b = y → Joined N a b
    have inc (x y) (h : s.observed x y) : B x y := by
      obtain ⟨p, rfl, rfl⟩ := h
      intro a b l r
      exact (Relation.ReflTransGen.single ((s.touch a p).mpr (.inl l))).tail
        ((s.touch p b).mpr (.inr r.symm))
    have cl : Closed B := by
      intro x y h a b l r
      obtain ⟨i, j, left, middle, right⟩ := (corner_iff _ _ _ _ _).mp h
      obtain ⟨p, rfl⟩ := s.row_onto i
      obtain ⟨q, rfl⟩ := s.col_onto j
      exact (left a q l rfl).trans
        ((joined_reverse (middle p q rfl rfl)).trans (right p b rfl r))
    exact fun h => h B inc cl e f rfl rfl
  · exact s.generated (A := completion s.observed)
      (fun a B inc _ => inc _ _ (s.observed_at a)) (completion_closed _)

theorem full_iff :
    (∀ x y, completion s.observed x y) ↔ Connected N := by
  refine ⟨fun h e f => (s.completion_iff e f).mp (h _ _), fun h x y => ?_⟩
  obtain ⟨a, rfl⟩ := s.row_onto x
  obtain ⟨b, rfl⟩ := s.col_onto y
  exact (s.completion_iff a b).mpr (h a b)

end Roles

#print axioms ternary_associative
#print axioms completion_closed
#print axioms Roles.completion_iff
#print axioms Roles.full_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
