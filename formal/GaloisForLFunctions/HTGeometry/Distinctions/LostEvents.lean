import GaloisForLFunctions.HTGeometry.Distinctions.EverywhereNeeded

/-!
# Which diagrams have a fact lost at every proper observation?

For arbitrary finite families of first readings on a nonempty
source there is an exact answer. Either some pattern is absent
and no such fact exists, or precisely two complementary events
are undecided everywhere upon every single omission.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

open Observations
variable {I X : Type*} {F : I → Setoid X} {A : Set I} {o x y : X}
  {P : Set X} {D : Set A}

def evenEvent (F : I → Setoid X) (A : Set I) (o : X) :=
  {x | Even (pattern F A o x).ncard}

theorem block_iff (n : ∀ i : A, Narrow (F i.val)) (o x y : X) {B : Set I}
    (l : B ⊆ A) :
    y ∈ block F B x ↔
      ∀ j : A, j.val ∈ B → (j ∈ pattern F A o x ↔ j ∈ pattern F A o y) := by
  refine ⟨fun k j t => (narrow_at n o x y j).mp (k _ t),fun k i t => ?_⟩
  exact (narrow_at n o x y ⟨_,l t⟩).mpr (k _ t)

theorem full_block_iff (n : ∀ i : A, Narrow (F i.val)) (o x y : X) :
    y ∈ block F A x ↔ pattern F A o x = pattern F A o y := by
  rw [block_iff n o x y Set.Subset.rfl]
  exact ⟨fun k => Set.ext fun j => k j j.property,fun e _ _ => by rw [e]⟩

theorem even_needed [Finite A] (n : ∀ i : A, Narrow (F i.val))
    (t : Function.Surjective (pattern F A o)) : Needs F A (evenEvent F A o) := by
  constructor
  · intro x y g
    change Even (pattern F A o x).ncard ↔ Even (pattern F A o y).ncard
    rw [(full_block_iff n o _ _).mp g]
  intro i x
  obtain ⟨y,e⟩ := t (toggle {i} (pattern F A o x))
  refine ⟨y,(block_iff n o _ _ Set.sdiff_subset).mpr ?_,?_⟩
  · intro j k
    exact ((two_lifts i _ _).mpr (.inr e) j (fun a => k.2 (congrArg Subtype.val a))).symm
  change Even (pattern F A o y).ncard ↔ ¬Even (pattern F A o x).ncard
  rw [e,toggle_even (Set.finite_singleton _) (Set.toFinite _),Set.ncard_singleton]
  have d := Nat.not_even_one
  tauto

theorem Needs.complement (h : Needs F A P) : Needs F A Pᶜ := by
  refine ⟨fun x y e => not_congr (h.1 x y e),fun i x => ?_⟩
  obtain ⟨y,t,v⟩ := h.2 i x
  exact ⟨y,t,not_congr v⟩

theorem Needs.events [Finite A] (h : Needs F A P) (k : Decoded F A o P) :
    P = evenEvent F A o ∨ P = (evenEvent F A o)ᶜ := by
  by_cases a : o ∈ P
  · left
    exact Set.ext fun x => (show x ∈ P ↔ (x ∈ P ↔ o ∈ P) from by tauto).trans (h.formula k x)
  right
  exact Set.ext fun x => (show x ∈ P ↔ ¬(x ∈ P ↔ o ∈ P) from by tauto).trans
    (not_congr (h.formula k x))

theorem decisions [Finite A] (n : ∀ i : A, Narrow (F i.val)) (o : X) :
    Needs F A P ↔ Function.Surjective (pattern F A o) ∧
      (P = evenEvent F A o ∨ P = (evenEvent F A o)ᶜ) := by
  refine ⟨fun h => ⟨h.onto o,h.events (h.decode o n)⟩,?_⟩
  rintro ⟨t,rfl|rfl⟩
  · exact even_needed n t
  exact (even_needed n t).complement

theorem truth_exists [Finite A] (n : ∀ i : A, Narrow (F i.val)) (o : X) :
    (∃ P, Needs F A P) ↔ Function.Surjective (pattern F A o) :=
  ⟨fun ⟨_,h⟩ => h.onto o,fun t => ⟨_,even_needed n t⟩⟩

theorem distinct_events (F : I → Setoid X) (A : Set I) (o : X) :
    evenEvent F A o ≠ (evenEvent F A o)ᶜ := by
  intro e
  have h := Set.ext_iff.mp e o
  rw [Set.mem_compl_iff] at h
  tauto

#print axioms even_needed
#print axioms Needs.events
#print axioms decisions
#print axioms truth_exists
#print axioms distinct_events

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
