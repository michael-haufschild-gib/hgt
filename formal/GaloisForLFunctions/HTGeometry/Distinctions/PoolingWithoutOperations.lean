import GaloisForLFunctions.HTGeometry.Distinctions.AllInvisibleAdditions

/-!
# The algebra of pooling is forced

Preservation of the one bit on arbitrary pooled collections forces a map on contexts. With finitely many profiles this map is onto, so the law for unions follows in every context.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

/-- A completely unrestricted reassignment of samples that preserves
the mark of every collection when pooled. -/
def Permitted (M : Set (Set X)) (F : Set X → Set X) :=
  ∀ A, ⋃₀ (F '' A) ∈ M ↔ ⋃₀ A ∈ M

/-- There are only finitely many distinguishable contextual responses. -/
def Few (M : Set (Set X)) := (Set.range (profile M)).Finite

theorem finite_profiles [Finite X] (M : Set (Set X)) : Few M := Set.finite_range _

theorem idle (M : Set (Set X)) : Permitted M id := fun _ => by rw [Set.image_id]

theorem Permitted.comp (h : Permitted M F) (g : Permitted M G) : Permitted M (F ∘ G) :=
  fun A => by rw [Set.image_comp,h,g]

theorem Permitted.single (h : Permitted M F) (S : Set X) : F S ∈ M ↔ S ∈ M := by
  simpa only [Set.image_singleton,Set.sUnion_singleton] using h {S}

theorem Permitted.two (h : Permitted M F) (S T : Set X) :
    F S ∪ F T ∈ M ↔ S ∪ T ∈ M := by
  simpa only [Set.image_insert_eq,Set.image_singleton,Set.sUnion_pair] using h {S,T}

theorem Permitted.extra (h : Permitted M F) (S : Set X) (A : Set (Set X)) :
    F S ∪ ⋃₀ (F '' A) ∈ M ↔ S ∪ ⋃₀ A ∈ M := by
  simpa only [Set.image_insert_eq,Set.sUnion_insert] using h (insert S A)

theorem Permitted.reflects (h : Permitted M F) (e : profile M (F S) = profile M (F T)) :
    profile M S = profile M T :=
  profiles.mpr fun U => (h.two S U).symm.trans ((profiles.mp e _).trans (h.two T U))

/-- Every observable context can still be supplied after a change. -/
def Covers (M : Set (Set X)) (F : Set X → Set X) :=
  ∀ T, ∃ S, profile M (F S) = profile M T

theorem Permitted.covers (h : Permitted M F) (k : Few M) : Covers M F := by
  let C := Set.range (profile M)
  haveI : Finite C := k
  have rep (t : C) : ∃ S, profile M S = t.val := t.property
  choose r l using rep
  let g : C → C := fun t => ⟨profile M (F (r t)),Set.mem_range_self _⟩
  have inj : Function.Injective g := by
    intro t u e
    exact Subtype.ext ((l t).symm.trans
      ((h.reflects (congrArg Subtype.val e)).trans (l u)))
  intro T
  obtain ⟨t,b⟩ := Finite.surjective_of_injective inj ⟨_,Set.mem_range_self T⟩
  exact ⟨r t,congrArg Subtype.val b⟩

theorem covered (c : Covers M F) :
    profile M S = profile M T ↔ ∀ U, F U ∪ S ∈ M ↔ F U ∪ T ∈ M := by
  refine ⟨fun e U => ?_,fun g => profiles.mpr fun U => ?_⟩
  · rw [Set.union_comm,Set.union_comm (F U),profiles.mp e]
  obtain ⟨V,b⟩ := c U
  rw [Set.union_comm,Set.union_comm T,← profiles.mp b,← profiles.mp b,g]

theorem Permitted.respects (h : Permitted M F) (c : Covers M F) :
    profile M (F S) = profile M (F T) ↔ profile M S = profile M T := by
  rw [covered c]
  simp only [h.two]
  exact (covered (F := id) (fun T => ⟨T,rfl⟩)).symm

theorem Permitted.unions (h : Permitted M F) (c : Covers M F) (A : Set (Set X)) :
    profile M (F (⋃₀ A)) = profile M (⋃₀ (F '' A)) :=
  (covered c).mpr fun S => (h.two _ _).trans (h.extra S A).symm

theorem Permitted.binary (h : Permitted M F) (c : Covers M F) (S T : Set X) :
    profile M (F (S ∪ T)) = profile M (F S ∪ F T) := by
  simpa only [Set.image_insert_eq,Set.image_singleton,Set.sUnion_pair] using h.unions c {S,T}

theorem Permitted.empty (h : Permitted M F) (c : Covers M F) :
    profile M (F ∅) = profile M ∅ := by
  simpa only [Set.image_empty,Set.sUnion_empty] using h.unions c ∅

#print axioms finite_profiles
#print axioms idle
#print axioms Permitted.comp
#print axioms Permitted.single
#print axioms Permitted.two
#print axioms Permitted.extra
#print axioms Permitted.reflects
#print axioms Permitted.covers
#print axioms covered
#print axioms Permitted.respects
#print axioms Permitted.unions
#print axioms Permitted.binary
#print axioms Permitted.empty

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
