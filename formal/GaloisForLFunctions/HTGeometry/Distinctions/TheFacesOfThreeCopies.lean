import GaloisForLFunctions.HTGeometry.Distinctions.CardinalCostOfMixedObservations

/-!
# The slices and restrictions of mixed observations

Two or three slices specify an arbitrary mixed sample even on an infinite population. Consecutive two-copy records already specify all one-copy restrictions.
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

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {N₃ : Triple X}
  {U₃ V₃ : Set (Option Bool × X)} {W : Set (Bool × X)}

/-- The part of a sample on a specified population. -/
def slice (U : Set (I × X)) (i : I) : Set X := {x | (i,x) ∈ U}

theorem slice_union (U V : Set (I × X)) (i : I) :
    slice (U ∪ V) i = slice U i ∪ slice V i := rfl

theorem slice_here (i : I) (S : Set X) : slice (port i '' S) i = S := by
  apply Set.ext
  intro x
  refine ⟨?_,fun a => ⟨x,a,rfl⟩⟩
  rintro ⟨y,b,w⟩
  have r : y = x := congrArg Prod.snd w
  exact r ▸ b

theorem slice_other (n : i ≠ j) (S : Set X) : slice (port i '' S) j = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨_,_,a⟩
  exact n (congrArg Prod.fst a)

def two (S T : Set X) := port false '' S ∪ port true '' T

def three (S T U : Set X) :=
  port (some false) '' S ∪ port none '' T ∪ port (some true) '' U

theorem left_two (S T : Set X) : slice (two S T) false = S := by
  rw [two,slice_union,slice_here,slice_other (by decide : true ≠ false),Set.union_empty]

theorem right_two (S T : Set X) : slice (two S T) true = T := by
  rw [two,slice_union,slice_here,slice_other (by decide : false ≠ true),Set.empty_union]

theorem left_three (S T U : Set X) : slice (three S T U) (some false) = S := by
  rw [three,slice_union,slice_union,slice_here,slice_other (by decide : none ≠ some false),
    slice_other (by decide : some true ≠ some false),Set.union_empty,Set.union_empty]

theorem mid_three (S T U : Set X) : slice (three S T U) none = T := by
  rw [three,slice_union,slice_union,slice_here,slice_other (by decide : some false ≠ none),
    slice_other (by decide : some true ≠ none),Set.empty_union,Set.union_empty]

theorem right_three (S T U : Set X) : slice (three S T U) (some true) = U := by
  rw [three,slice_union,slice_union,slice_here,slice_other (by decide : some false ≠ some true),
    slice_other (by decide : none ≠ some true),Set.empty_union,Set.empty_union]

theorem covered_two (W : Set (Bool × X)) : two (slice W false) (slice W true) = W := by
  apply Set.ext
  rintro ⟨i,x⟩
  have h (i : Bool) : (i,x) ∈ two (slice W false) (slice W true) ↔ (i,x) ∈ W := by
    change x ∈ slice (two (slice W false) (slice W true)) i ↔ x ∈ slice W i
    cases i
    · rw [left_two]
    rw [right_two]
  exact h _

theorem covered_three (W : Set (Option Bool × X)) :
    three (slice W (some false)) (slice W none) (slice W (some true)) = W := by
  apply Set.ext
  rintro ⟨i,x⟩
  change x ∈ slice (three _ _ _) i ↔ x ∈ slice W i
  rcases i with _|(_|_)
  · rw [mid_three]
  · rw [left_three]
  rw [right_three]

theorem two_union (S T U V : Set X) : two (S ∪ T) (U ∪ V) = two S U ∪ two T V := by
  rw [two,two,two,Set.image_union,Set.image_union]
  ac_rfl

theorem pair_test :
    pair K i j = B ↔
      ∀ S T, port i '' S ∪ port j '' T ∈ K ↔ two S T ∈ B := by
  have b (S T : Set X) :
      two S T ∈ pair K i j ↔ port i '' S ∪ port j '' T ∈ K := by
    change changeIndex (chooseCopy i j) '' two S T ∈ K ↔ _
    rw [two,Set.image_union,← Set.image_comp,← Set.image_comp]
    rfl
  constructor
  · intro l S T
    rw [← b,l]
  intro l
  apply Set.ext
  intro U
  rw [← covered_two U,b,l]

theorem left_test :
    pair N₃ (some false) none = B ↔ ∀ S T, three S T ∅ ∈ N₃ ↔ two S T ∈ B := by
  simp only [pair_test,three,Set.image_empty,Set.union_empty]

theorem right_test :
    pair N₃ none (some true) = B ↔ ∀ T U, three ∅ T U ∈ N₃ ↔ two T U ∈ B := by
  simp only [pair_test,three,Set.image_empty,Set.empty_union]

theorem outer_test :
    pair N₃ (some false) (some true) = B ↔ ∀ S U, three S ∅ U ∈ N₃ ↔ two S U ∈ B := by
  simp only [pair_test,three,Set.image_empty,Set.union_empty]

theorem Joint.left (h : Joint M B) (S : Set X) : two S ∅ ∈ B ↔ S ∈ M := by
  rw [two,Set.image_empty,Set.union_empty,h false]

theorem Joint.right (h : Joint M B) (T : Set X) : two ∅ T ∈ B ↔ T ∈ M := by
  rw [two,Set.image_empty,Set.empty_union,h true]

theorem joint_three (h : Joint M B) (l : Joint M C)
    (a : pair N₃ (some false) none = B) (b : pair N₃ none (some true) = C) :
    Joint M N₃ := by
  have q (i j : Option Bool) {K} (t : pair N₃ i j = K) (r : Joint M K) :
      Presents M N₃ (port i) ∧ Presents M N₃ (port j) := by
    constructor
    · intro S
      simpa only [Set.image_empty,Set.union_empty] using ((pair_test.mp t S ∅).trans (r.left S))
    intro S
    simpa only [Set.image_empty,Set.empty_union] using ((pair_test.mp t ∅ S).trans (r.right S))
  rintro (_|(_|_))
  · exact (q _ _ a h).2
  · exact (q _ _ a h).1
  exact (q _ _ b l).2

#print axioms slice_union
#print axioms slice_here
#print axioms slice_other
#print axioms left_two
#print axioms right_two
#print axioms left_three
#print axioms mid_three
#print axioms right_three
#print axioms covered_two
#print axioms covered_three
#print axioms two_union
#print axioms pair_test
#print axioms left_test
#print axioms right_test
#print axioms outer_test
#print axioms Joint.left
#print axioms Joint.right
#print axioms joint_three

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
