import GaloisForLFunctions.HTGeometry.Distinctions.OrderMapsClassification

/-!
# Which low resolution maps come from places?

A nonconstant threshold is a map of places exactly when it tests one
least loss. Constant maps require a target for a constant function,
unless their source has no places.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Maps

variable {X Y : Type*} {p : Setoid Y} {q : Setoid X}

theorem step_active (n : p ≠ ⊥) {x y : X} (m : ¬q x y) :
    ¬step p q ⊥ x y := fun k => n (le_bot_iff.mp (((step_at _ _ _ _ _).mp k).resolve_right m))

theorem step_atom (n : p ≠ ⊥) (m : q ≠ ⊤) (w : FromPoints (step p q)) : IsAtom p := by
  obtain ⟨f,h⟩ := w
  obtain ⟨x,y,k⟩ := visible.mp m
  have d := step_active n k
  rw [h] at d
  change f x ≠ f y at d
  have e (s : Setoid Y) : p ≤ s ↔ collapse (duo d) ≤ s := by
    have u := step_at p q s x y
    rw [h,or_iff_left k] at u
    rw [collapse_le]
    exact u.symm
  have v := le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)
  rw [v]
  exact atom_collapse _

theorem step_of_atom (l : Narrow q) (h : IsAtom p) : FromPoints (step p q) := by
  obtain ⟨t,rfl⟩ := atom_iff.mp h
  apply slot_induction (P := fun d => FromPoints (step (collapse d) q)) _ t
  intro a b n
  obtain ⟨S,rfl⟩ := narrow_iff.mp l
  refine ⟨fun x => if x ∈ S then a else b,funext fun r => ?_⟩
  apply Setoid.ext
  intro x y
  rw [step_at,collapse_le,asks]
  change _ ↔ r (if x ∈ S then a else b) (if y ∈ S then a else b)
  by_cases i : x ∈ S <;> by_cases j : y ∈ S
  · rw [if_pos i,if_pos j]; exact iff_of_true (.inr (iff_of_true i j)) (r.refl _)
  · rw [if_pos i,if_neg j,or_iff_left (fun k => j (k.mp i))]
  · rw [if_neg i,if_pos j,or_iff_left (fun k => i (k.mpr j))]
    exact ⟨fun u => r.symm u,fun u => r.symm u⟩
  rw [if_neg i,if_neg j]; exact iff_of_true (.inr (iff_of_false i j)) (r.refl _)

theorem step_points (l : Narrow q) :
    FromPoints (step p q) ↔ IsAtom p ∨ ((p = ⊥ ∨ q = ⊤) ∧ Nonempty (X → Y)) := by
  constructor
  · intro h
    by_cases k : p = ⊥ ∨ q = ⊤
    · obtain ⟨f,_⟩ := h
      exact .inr ⟨k,⟨f⟩⟩
    exact .inl (step_atom (fun e => k (.inl e)) (fun e => k (.inr e)) h)
  rintro (h|⟨k,⟨g⟩⟩)
  · exact step_of_atom l h
  have z : ∃ f : X → Y, ∀ x y, f x = f y := by
    by_cases t : Nonempty X
    · exact ⟨fun _ => g (Classical.choice t),fun _ _ => rfl⟩
    exact ⟨g,fun x => (t ⟨x⟩).elim⟩
  obtain ⟨f,j⟩ := z
  refine ⟨f,funext fun r => Setoid.ext fun x y => ?_⟩
  rw [step_at]
  change _ ↔ r (f x) (f y)
  rw [j x y]
  refine iff_of_true ?_ (r.refl _)
  rcases k with rfl|rfl
  · exact .inl bot_le
  exact .inr trivial

#print axioms step_atom
#print axioms step_of_atom
#print axioms step_points

end Maps

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
