import GaloisForLFunctions.HTGeometry.Distinctions.TowardARecord

/-!
# An intrinsic test by the geometry of all parallel cubes

A full set of possible readings produces parallel smaller cubes
on each side. Shortest paths among their anchors force two
adjacent such cubes, hence one cube of the required dimension.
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

theorem Greedy.slice (g : Greedy C) (i : I) (o : Set I) : Greedy (face C {i} o) := by
  rintro S ⟨s,a⟩ T ⟨t,b⟩ n
  obtain ⟨j,d,p⟩ := g S s T t n
  have h := (bit_face _ _ _).mp a
  have k := (bit_face _ _ _).mp b
  have e : i ≠ j := fun r => d (by rw [← r]; exact k.trans h.symm)
  exact ⟨j,d,p,(bit_face _ _ _).mpr (by simp [mem_toggle,e,h])⟩

theorem AllParallel.slice (p : AllParallel C) (i : I) (o : Set I) :
    AllParallel (face C {i} o) := by
  intro A
  by_cases a : i ∈ A
  · rw [slice_empty a]; exact fun _ h => h.elim
  rw [slice_rooms a]
  exact (p A).slice i o

theorem closer (h : i ∈ toggle T S) :
    toggle T (toggle {i} S) = toggle T S \ {i} := by
  ext j
  by_cases e : j = i
  · subst j
    rw [mem_toggle] at h
    simp only [mem_toggle,Set.mem_sdiff,Set.mem_singleton_iff]
    tauto
  simp [mem_toggle,e]

theorem Greedy.cross [Finite I] (p : Greedy C) (s : S ∈ C) (t : T ∈ C)
    (d : i ∈ toggle T S) : ∃ U ∈ C, toggle {i} U ∈ C := by
  let M := {D | ∃ V ∈ C, D = toggle T V ∧ i ∈ D}
  obtain ⟨_,⟨U,u,rfl,b⟩,k⟩ := (Set.toFinite M).exists_minimal
    (show M.Nonempty from ⟨_,_,s,rfl,d⟩)
  obtain ⟨j,f,a⟩ := p U u T t (fun h => b (by rw [h]))
  by_cases e : i = j
  · exact ⟨U,u,e.symm ▸ a⟩
  have m : toggle T U \ {j} ∈ M := ⟨_,a,(closer f).symm,b,e⟩
  exact ((k m Set.sdiff_subset f).2 rfl).elim

theorem sides (n : i ∉ A) (p : insert i A ∈ shattered C) (o : Set I) :
    A ∈ shattered (face C {i} o) := by
  intro V
  obtain ⟨T,k,h⟩ := p (patch {i} V o)
  refine ⟨T,⟨k,(bit_face _ _ _).mpr ?_⟩,?_⟩
  · exact (match_iff.mp h i (.inl rfl)).trans (match_iff.mp (patch_in _ _ _) _ rfl)
  exact fun j a => (entry _).trans (patch_out {i} V o j (fun t =>
    n ((show j = i from t) ▸ a))) (h j (.inr a))

theorem AllParallel.full [Finite I] (g : AllParallel C) (p : A ∈ shattered C) :
    A ∈ fixedOutside C := by
  have h := Set.toFinite A
  induction A,h using Set.Finite.induction_on generalizing C with
  | empty =>
    obtain ⟨S,s,_⟩ := p ∅
    rw [has_room,rooms_empty]; exact ⟨S,s⟩
  | @insert i A n _ ih =>
    have step (o : Set I) : ∃ S ∈ rooms C A, i ∈ S ↔ i ∈ o := by
      have t := has_room.mp (ih (g.slice i o) (sides n p o))
      rw [slice_rooms n] at t
      obtain ⟨S,s,e⟩ := t
      exact ⟨S,s,(bit_face _ _ _).mp e⟩
    obtain ⟨S,s,z⟩ := step ∅
    obtain ⟨T,t,y⟩ := step {i}
    obtain ⟨U,u,v⟩ := (g A).cross s t (i := i) (fun e => (z.mp (e.mp (y.mpr rfl))).elim)
    have r : U ∈ rooms (rooms C A) {i} := by
      intro V k
      rw [erased,Set.mem_insert_iff,Set.mem_singleton_iff] at k
      exact k.elim (fun h => h.symm ▸ u) (fun h => h.symm ▸ v)
    rw [join,Set.union_comm,Set.singleton_union] at r
    exact has_room.mpr ⟨_,r⟩

theorem geometry [Finite I] : Independent C ↔ AllParallel C :=
  ⟨every_parallel,fun k _ p => k.full p⟩

#print axioms Greedy.slice
#print axioms AllParallel.slice
#print axioms closer
#print axioms Greedy.cross
#print axioms sides
#print axioms AllParallel.full
#print axioms geometry

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
