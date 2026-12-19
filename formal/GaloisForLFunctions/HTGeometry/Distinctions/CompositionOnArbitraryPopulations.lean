import GaloisForLFunctions.HTGeometry.Distinctions.TheFacesOfThreeCopies

/-!
# Composition for populations of any size

Transport each outside sample to a representative in the middle population. The union with the middle sample determines one joint bit, without any assumption of closure under infinite replacements.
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

/-- A choice of representatives for a population's states in another one. -/
def Translate (K : Set (Set (I × X))) (i j : I) (F : Set X → Set X) :=
  ∀ S, profile K (port i '' F S) = profile K (port j '' S)

theorem choose_translate (h : Exhaustive M K) (i j : I) :
    ∃ F, Translate K i j F := by
  have r := h.2 i
  choose f b using r
  exact ⟨fun S => f (port j '' S),fun S => b (port j '' S)⟩

theorem Translate.binary (h : Exhaustive M K) (t : Translate K i j F) (S T : Set X) :
    profile M (F (S ∪ T)) = profile M (F S ∪ F T) := by
  apply (h.1 i).reflects
  rw [t,Set.image_union,Set.image_union,combine (t S) (t T)]

theorem Translate.empty (h : Exhaustive M K) (t : Translate K i j F) :
    profile M (F ∅) = profile M ∅ := by
  apply (h.1 i).reflects
  rw [t,Set.image_empty,Set.image_empty]

theorem Translate.covers (h : Exhaustive M K) (t : Translate K i j F) : Covers M F := by
  intro S
  obtain ⟨T,l⟩ := h.2 j (port i '' S)
  exact ⟨T,(h.1 i).reflects _ _ ((t T).trans l)⟩

theorem Translate.left (h : Joint M B) (t : Translate B true false F) (S T : Set X) :
    F S ∪ T ∈ M ↔ two S T ∈ B := by
  rw [← h true,Set.image_union,two,profiles.mp (t S)]

theorem Translate.right (h : Joint M B) (t : Translate B false true F) (S T : Set X) :
    S ∪ F T ∈ M ↔ two S T ∈ B := by
  rw [← h false,Set.image_union,two,Set.union_comm,Set.union_comm (port false '' S),
    profiles.mp (t T)]

/-- An arbitrary context can be supplied in the middle population.
This recovers the profile of an entire side of any legal extension. -/
theorem Translate.promote (h : Exhaustive M K) (t : Translate B false true F)
    (b : pair K i j = B) : Translate K i j F := by
  intro S
  apply profiles.mpr
  intro U
  obtain ⟨T,l⟩ := h.2 i U
  have w : Joint M B := b ▸ restrict_joint h.1 _
  rw [Set.union_comm,Set.union_comm (port j '' S),← profiles.mp l,← profiles.mp l,
    ← Set.image_union,h.1 i,pair_test.mp b,← t.right w]

theorem Translate.promote_left (h : Exhaustive M K) (t : Translate B true false F)
    (b : pair K i j = B) : Translate K j i F := by
  intro S
  apply profiles.mpr
  intro U
  obtain ⟨T,l⟩ := h.2 j U
  have w : Joint M B := b ▸ restrict_joint h.1 _
  have p := profiles.mp l (port i '' S)
  rw [Set.union_comm,Set.union_comm (port i '' S),← profiles.mp l,← p,
    ← Set.image_union,h.1 j,Set.union_comm (port j '' T),pair_test.mp b,
    ← t.left w,Set.union_comm]

/-- Translate to the middle population and take the sample there. -/
def merged (F G : Set X → Set X) (W : Set (Option Bool × X)) :=
  F (slice W (some false)) ∪ slice W none ∪ G (slice W (some true))

def glue (M : Set (Set X)) (F G : Set X → Set X) : Triple X :=
  {W | merged F G W ∈ M}

theorem merge_formula (F G : Set X → Set X) (S T U : Set X) :
    merged F G (three S T U) = F S ∪ T ∪ G U := by
  rw [merged,left_three,mid_three,right_three]

theorem glued_faces (h : Exhaustive M B) (t : Translate B true false F)
    (l : Exhaustive M C) (w : Translate C false true G) :
    pair (glue M F G) (some false) none = B ∧ pair (glue M F G) none (some true) = C := by
  constructor
  · apply left_test.mpr
    intro S T
    change merged _ _ _ ∈ M ↔ _
    rw [merge_formula,Set.union_comm,profiles.mp (w.empty l),Set.empty_union,t.left h.1]
  apply right_test.mpr
  intro T U
  change merged _ _ _ ∈ M ↔ _
  rw [merge_formula,Set.union_assoc,profiles.mp (t.empty h),Set.empty_union,w.right l.1]

theorem merge_union (h : Exhaustive M B) (t : Translate B true false F)
    (l : Exhaustive M C) (w : Translate C false true G) (U V : Set (Option Bool × X)) :
    profile M (merged F G (U ∪ V)) = profile M (merged F G U ∪ merged F G V) := by
  simp only [merged,slice_union]
  refine (combine (combine (t.binary h _ _) rfl) (w.binary l _ _)).trans ?_
  apply congrArg (profile M)
  ac_rfl

theorem merge_equal (h : Exhaustive M B) (t : Translate B true false F)
    (l : Exhaustive M C) (w : Translate C false true G)
    (b : profile M (merged F G U₃) = profile M (merged F G V₃)) :
    profile (glue M F G) U₃ = profile (glue M F G) V₃ := by
  apply profiles.mpr
  intro W
  change merged F G (U₃ ∪ W) ∈ M ↔ merged F G (V₃ ∪ W) ∈ M
  exact same_mark ((merge_union h t l w _ _).trans
    ((add_context b _).trans (merge_union h t l w _ _).symm))

theorem all_three (h : Exhaustive M B) (t : Translate B true false F)
    (l : Exhaustive M C) (w : Translate C false true G) :
    Exhaustive M (glue M F G) := by
  have p := glued_faces h t l w
  refine ⟨joint_three h.1 l.1 p.1 p.2,?_⟩
  intro i Z
  obtain ⟨S,u⟩ := t.covers h (merged F G Z)
  obtain ⟨T,v⟩ := w.covers l (merged F G Z)
  rcases i with _|(_|_)
  · refine ⟨merged F G Z,merge_equal h t l w ?_⟩
    have b (A : Set X) : port (none : Option Bool) '' A = three ∅ A ∅ := by
      rw [three,Set.image_empty,Set.image_empty,Set.empty_union,Set.union_empty]
    rw [b,merge_formula,Set.union_assoc,add_context (t.empty h),Set.empty_union,
      Set.union_comm,add_context (w.empty l),Set.empty_union]
  · refine ⟨S,merge_equal h t l w ?_⟩
    have b : port (some false) '' S = three S ∅ ∅ := by
      rw [three,Set.image_empty,Set.image_empty,Set.union_empty,Set.union_empty]
    rw [b,merge_formula,Set.union_empty,Set.union_comm,add_context (w.empty l),Set.empty_union,u]
  refine ⟨T,merge_equal h t l w ?_⟩
  have b : port (some true) '' T = three ∅ ∅ T := by
    rw [three,Set.image_empty,Set.image_empty,Set.empty_union,Set.empty_union]
  rw [b,merge_formula,Set.union_empty,add_context (t.empty h),Set.empty_union,v]

#print axioms choose_translate
#print axioms Translate.binary
#print axioms Translate.empty
#print axioms Translate.covers
#print axioms Translate.left
#print axioms Translate.right
#print axioms Translate.promote
#print axioms Translate.promote_left
#print axioms merge_formula
#print axioms glued_faces
#print axioms merge_union
#print axioms merge_equal
#print axioms all_three

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
