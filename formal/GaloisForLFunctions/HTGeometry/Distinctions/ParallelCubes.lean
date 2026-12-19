import GaloisForLFunctions.HTGeometry.Distinctions.ExistenceOfErasures

/-!
# The space of parallel full cubes

Mark every point of every contained cube with the given free
directions. Varying the anchor inside that cube changes nothing.
The cube operation composes by union of its free directions.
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

def rooms (C : Set (Set I)) (A : Set I) := {S | block entry Aᶜ S ⊆ C}

def face (C : Set (Set I)) (B o : Set I) := C ∩ block entry B o

theorem room_iff : S ∈ rooms C A ↔ ∀ T, toggle T S ⊆ A → T ∈ C :=
  ⟨fun a _ t => a (match_toggle.mpr t),fun h _ t => h _ (match_toggle.mp t)⟩

theorem has_room : A ∈ fixedOutside C ↔ (rooms C A).Nonempty := Iff.rfl

theorem contains (s : S ∈ rooms C A) : S ∈ C :=
  s (fun _ _ => (entry _).refl _)

theorem rooms_empty (C : Set (Set I)) : rooms C ∅ = C := by
  apply Set.Subset.antisymm (fun _ s => contains s)
  intro S t T k
  have e : T = S := Set.ext fun i => match_iff.mp k i (fun h => h.elim)
  exact e.symm ▸ t

theorem anchor (s : S ∈ rooms C A) (t : T ∈ block entry Aᶜ S) : T ∈ rooms C A :=
  fun _ h => s (fun i k => (entry i).trans (t i k) (h i k))

theorem join (C : Set (Set I)) (A B : Set I) : rooms (rooms C A) B = rooms C (A ∪ B) := by
  ext S
  constructor
  · intro s T e
    have h : patch A T S ∈ block entry Bᶜ S := by
      intro i k
      by_cases a : i ∈ A
      · exact patch_in _ _ _ i a
      exact (entry _).trans (e i (fun r => r.elim a k)) (patch_out _ _ _ i a)
    exact s h (fun i k => (entry _).symm (patch_out _ _ _ i k))
  intro s T e U h
  exact s (fun i k => (entry _).trans (e i (fun v => k (.inr v))) (h i (fun v => k (.inl v))))

theorem lift_pattern (p : B ∈ shattered (rooms C A)) : A ∪ B ∈ shattered C := by
  intro T
  obtain ⟨S,s,b⟩ := p T
  refine ⟨_,s (patch_out A S T),?_⟩
  intro i h
  by_cases a : i ∈ A
  · exact patch_in _ _ _ _ a
  exact (entry _).trans (b _ (h.resolve_left a)) (patch_out _ _ _ _ a)

theorem parallel (k : Independent C) (A : Set I) : Independent (rooms C A) := by
  intro B b
  rw [has_room,join]
  exact has_room.mp (k (lift_pattern b))

theorem slice_empty (a : i ∈ A) (o : Set I) :
    rooms (face C {i} o) A = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro S t
  have u := room_iff.mp t (toggle {i} S) (by rw [return_diff]; exact Set.singleton_subset_iff.mpr a)
  have e := (match_iff.mp u.2 i rfl).trans (match_iff.mp (contains t).2 i rfl).symm
  simp [mem_toggle] at e

theorem slice_rooms (n : i ∉ A) (o : Set I) :
    rooms (face C {i} o) A = face (rooms C A) {i} o := by
  ext S
  constructor
  · intro t
    exact ⟨fun _ m => (t m).1,(contains t).2⟩
  rintro ⟨s,b⟩ T h
  exact ⟨s h,by rintro _ rfl; exact (entry _).trans (b _ rfl) (h _ n)⟩

#print axioms has_room
#print axioms contains
#print axioms rooms_empty
#print axioms anchor
#print axioms join
#print axioms lift_pattern
#print axioms parallel
#print axioms slice_empty
#print axioms slice_rooms

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
