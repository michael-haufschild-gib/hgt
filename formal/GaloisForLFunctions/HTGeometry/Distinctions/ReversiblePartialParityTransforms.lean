import GaloisForLFunctions.HTGeometry.Distinctions.SignedQuantizationWithClipping

/-!
# A reversible choice at every address bit

At each axis, leave the pair alone or replace one of its two halves by their XOR. Different axes commute. Hence encoding and decoding can use exactly the same order and selectors.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Tile

open Finset
open Pool.BinaryRank (two_values)

variable {X I J : Type*} {f g : X → ZMod 2} {c : X → I} {D : X → I → ZMod 2}
  {a : I → ZMod 2} {n t r d b : ℕ}

variable {S T : Set X} {i j : X} {o : X → Option Bool}

/-- The opposite face at one address bit. -/
def cross (i : X) (S : Set X) : Set X :=
  {j | if j = i then i ∉ S else j ∈ S}

theorem cross_at (i : X) (S : Set X) : i ∈ cross i S ↔ i ∉ S := by
  simp [cross]

theorem cross_other (h : j ≠ i) (S : Set X) : j ∈ cross i S ↔ j ∈ S := by
  simp [cross,h]

theorem cross_twice (i : X) (S : Set X) : cross i (cross i S) = S := by
  apply Set.ext
  intro j
  by_cases h : j = i
  · subst j
    simp only [cross_at,not_not]
  rw [cross_other h,cross_other h]

theorem cross_commute (i j : X) (S : Set X) :
    cross i (cross j S) = cross j (cross i S) := by
  by_cases h : i = j
  · rw [h]
  apply Set.ext
  intro k
  by_cases a : k = i
  · subst k
    rw [cross_at,cross_other h,cross_other h,cross_at]
  by_cases b : k = j
  · subst k
    rw [cross_other a,cross_at,cross_at,cross_other a]
  rw [cross_other a,cross_other b,cross_other b,cross_other a]

/-- The selector tells which half is to receive the XOR. No selection
at an axis leaves both halves unchanged. -/
def active (o : X → Option Bool) (i : X) (S : Set X) :=
  o i = some (decide (i ∈ S))

def axis (o : X → Option Bool) (i : X) (f : Set X → ZMod 2) (S : Set X) :=
  if active o i S then f S + f (cross i S) else f S

theorem no_second (h : active o i S) : ¬active o i (cross i S) := by
  by_cases t : i ∈ S <;> simp [active,cross_at,t] at h ⊢ <;> simp [h]

theorem other_axis (o : X → Option Bool) (h : i ≠ j) (S : Set X) :
    active o i (cross j S) ↔ active o i S := by
  simp [active,cross_other h]

theorem axis_twice (o : X → Option Bool) (i : X) (f : Set X → ZMod 2) :
    axis o i (axis o i f) = f := by
  have zz (a : ZMod 2) : a + a = 0 := by
    rcases two_values a with rfl|rfl <;> decide
  funext S
  by_cases h : active o i S
  · simp only [axis,if_pos h,if_neg (no_second h),add_assoc,zz,add_zero]
  simp only [axis,if_neg h]

theorem axis_commute (o : X → Option Bool) (i j : X) (f : Set X → ZMod 2) :
    axis o i (axis o j f) = axis o j (axis o i f) := by
  by_cases h : i = j
  · rw [h]
  funext S
  simp only [axis,other_axis o h,other_axis o (Ne.symm h),cross_commute i j]
  by_cases a : active o i S <;> by_cases b : active o j S <;> simp only [a,b,if_true,if_false]
  ac_rfl

def sweep (o : X → Option Bool) (L : List X) (f : Set X → ZMod 2) :=
  L.foldr (axis o) f

theorem through (o : X → Option Bool) (i : X) (L : List X) (f : Set X → ZMod 2) :
    axis o i (sweep o L f) = sweep o L (axis o i f) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change axis o i (axis o j (sweep o L f)) = axis o j (sweep o L (axis o i f))
    rw [axis_commute,ih]

/-- Every partial orientation is its own inverse. Repeating an axis is
also allowed. No independence of the source bits is required. -/
theorem inverse_sweep (o : X → Option Bool) (L : List X) (f : Set X → ZMod 2) :
    sweep o L (sweep o L f) = f := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change axis o j (sweep o L (axis o j (sweep o L f))) = f
    rw [← through,axis_twice,ih]

#print axioms cross_at
#print axioms cross_other
#print axioms cross_twice
#print axioms cross_commute
#print axioms no_second
#print axioms other_axis
#print axioms axis_twice
#print axioms axis_commute
#print axioms through
#print axioms inverse_sweep

end Tile

end GaloisForLFunctions.HTGeometry.Distinctions
