import GaloisForLFunctions.HTGeometry.Distinctions.ParallelCubes

/-!
# Independence passes to faces

A shattered set on one side of a place has a full cube. If
the first available cube lies on the wrong side, both sides
realize all patterns and the larger direction set has a full
cube as well. This proves the inheritance one place at a time.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

theorem bit_face (S o : Set I) (i : I) :
    S ∈ block entry {i} o ↔ (i ∈ S ↔ i ∈ o) := by simp [match_iff]

theorem excludes (a : A ∈ shattered (face C {i} o)) : i ∉ A := by
  intro k
  obtain ⟨T,t,e⟩ := a (toggle {i} o)
  have l := (match_iff.mp e _ k).symm.trans ((bit_face _ _ _).mp t.2)
  simp [mem_toggle] at l

theorem extend_bit (n : i ∉ A) (a : A ∈ shattered (face C {i} o))
    (s : S ∈ rooms C A) (u : ¬(i ∈ S ↔ i ∈ o)) : insert i A ∈ shattered C := by
  intro T
  by_cases t : i ∈ T ↔ i ∈ o
  · obtain ⟨V,⟨v,h⟩,e⟩ := a T
    refine ⟨V,v,match_iff.mpr ?_⟩
    rintro j (rfl|l)
    · exact ((bit_face _ _ _).mp h).trans t.symm
    exact match_iff.mp e j l
  refine ⟨_,s (patch_out A S T),match_iff.mpr ?_⟩
  rintro j (rfl|l)
  · exact (match_iff.mp (patch_out A S T) _ n).trans (by tauto)
  exact match_iff.mp (patch_in A S T) j l

theorem slice (p : Independent C) (i : I) (o : Set I) : Independent (face C {i} o) := by
  intro A a
  have n := excludes a
  rw [has_room,slice_rooms n]
  have r : A ∈ shattered C := by
    intro T
    obtain ⟨V,h,e⟩ := a T
    exact ⟨V,h.1,e⟩
  obtain ⟨S,s⟩ := has_room.mp (p r)
  by_cases h : i ∈ S ↔ i ∈ o
  · exact ⟨S,s,(bit_face _ _ _).mpr h⟩
  obtain ⟨T,t⟩ := has_room.mp (p (extend_bit n a s h))
  have b : patch {i} T o ∈ rooms C (insert i A) := anchor t (match_toggle.mpr
    ((match_toggle.mp (patch_out {i} T o)).trans (Set.singleton_subset_iff.mpr (.inl rfl))))
  exact ⟨_,fun _ m => b (match_toggle.mpr
    ((match_toggle.mp m).trans (Set.subset_insert _ _))),patch_in {i} T o⟩

theorem face_insert (C : Set (Set I)) (o B : Set I) (i : I) :
    face C (insert i B) o = face (face C B o) {i} o := by
  ext S
  change S ∈ C ∧ S ∈ block entry (insert i B) o ↔
    (S ∈ C ∧ S ∈ block entry B o) ∧ S ∈ block entry {i} o
  rw [bit_face]
  simp only [match_iff,Set.forall_mem_insert]
  tauto

theorem face_inherits (p : Independent C) (b : B.Finite) (o : Set I) :
    Independent (face C B o) := by
  induction B,b using Set.Finite.induction_on with
  | empty =>
    have h : face C ∅ o = C :=
      Set.Subset.antisymm Set.inter_subset_left (fun _ t => ⟨t,fun _ k => k.elim⟩)
    rw [h]; exact p
  | @insert i B _ _ ih => rw [face_insert]; exact slice ih i o

#print axioms bit_face
#print axioms excludes
#print axioms extend_bit
#print axioms slice
#print axioms face_insert
#print axioms face_inherits

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
