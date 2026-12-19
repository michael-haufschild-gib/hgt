import GaloisForLFunctions.HTGeometry.Distinctions.EquivalenceOfExhaustiveCopies

/-!
# The state of a mixed sample

When one population exhausts the profiles, each mixed sample has a unique value in its closed order. This value carries unions to joins. Each further exhaustive copy must realize a symmetry of the same order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {z w : Set Y → Closed M} {U' V' : Set Y}

def blend (g : Complete M) (R W : Closed M) : Closed M :=
  close g (R.val ∪ W.val)

theorem blend_close (g : Complete M) (S T : Set X) :
    blend g (close g S) (close g T) = close g (S ∪ T) :=
  (close_equal g).mpr (combine (g S) (g T))

theorem blend_le (g : Complete M) (R W B : Closed M) :
    blend g R W ≤ B ↔ R ≤ B ∧ W ≤ B := by
  rw [blend,contained,Set.union_subset_iff]
  rfl

theorem Symmetry.blends (h : Symmetry M e) (g : Complete M) (R W : Closed M) :
    e (blend g R W) = blend g (e R) (e W) := by
  have b (B : Closed M) : e (blend g R W) ≤ B ↔ blend g (e R) (e W) ≤ B := by
    rw [h.above,blend_le,blend_le,h.above,h.above]
  exact le_antisymm ((b _).mpr le_rfl) ((b _).mp le_rfl)

/-- The value of a mixed sample as an observable state in the reference copy. -/
def Value (N : Set (Set Y)) (a : X → Y) (z : Set Y → Closed M) :=
  ∀ U, profile N U = profile N (a '' (z U).val)

theorem Value.unique (g : Complete M) (h : Presents M N a)
    (t : Value N a z) (l : Value N a w) : z = w := by
  funext U
  have e := (close_equal g).mpr (h.reflects _ _ ((t U).symm.trans (l U)))
  rwa [back,back] at e

theorem Value.states (g : Complete M) (h : Presents M N a)
    (t : Value N a z) : z U' = z V' ↔ profile N U' = profile N V' := by
  constructor
  · intro e
    rw [t U',t V',e]
  intro l
  have q := (close_equal g).mpr (h.reflects _ _ ((t _).symm.trans (l.trans (t _))))
  rwa [back,back] at q

theorem Value.exhausts (t : Value N a z) : Exhausts N a :=
  fun U => ⟨_,(t U).symm⟩

theorem evaluation (g : Complete M) (h : Presents M N a) (l : Exhausts N a) :
    ∃! z : Set Y → Closed M, Value N a z := by
  have r {S T : Set X} := h.equal (S := S) (T := T) l
  choose F t using l
  let z (U : Set Y) := close g (F U)
  have q : Value N a z :=
    fun U => ((r.mpr (g (F U))).trans (t U)).symm
  exact ⟨z,q,fun _ v => v.unique g h q⟩

/-- The bit of a mixed sample is the colour of its value. -/
def painted (z : Set Y → Closed M) := {U | (z U).val ∈ M}

def Joins (g : Complete M) (z : Set Y → Closed M) :=
  ∀ U V, z (U ∪ V) = blend g (z U) (z V)

def Based (g : Complete M) (a : X → Y) (z : Set Y → Closed M) :=
  ∀ S, z (a '' S) = close g S

theorem Value.joins (g : Complete M) (h : Presents M N a) (t : Value N a z) :
    Joins g z := by
  intro U V
  have l := combine (t U) (t V)
  rw [← Set.image_union] at l
  have b := (close_equal g).mpr (h.reflects _ _ ((t _).symm.trans l))
  rw [back] at b
  exact b

theorem Value.based (g : Complete M) (h : Presents M N a) (t : Value N a z) :
    Based g a z := by
  intro S
  have l := (close_equal g).mpr (h.reflects _ _ (t (a '' S)))
  rw [back] at l
  exact l.symm

theorem Value.paint (h : Presents M N a) (t : Value N a z) : N = painted z :=
  Set.ext fun U => (same_mark (t U)).trans (h _)

theorem Value.matches (g : Complete M) (h : Presents M N a) (t : Value N a z) :
    Matches g N a b e ↔ ∀ S, z (b '' S) = e (close g S) := by
  constructor
  · intro l S
    have m := (close_equal g).mpr (h.reflects _ _ ((t _).symm.trans (l S)))
    rwa [back,back] at m
  intro l S
  rw [t (b '' S),l]

#print axioms blend_close
#print axioms blend_le
#print axioms Symmetry.blends
#print axioms Value.unique
#print axioms Value.states
#print axioms Value.exhausts
#print axioms evaluation
#print axioms Value.joins
#print axioms Value.based
#print axioms Value.paint
#print axioms Value.matches

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
