import GaloisForLFunctions.HTGeometry.Distinctions.ContextsOfOneBit

/-!
# When an arbitrary union of replacements is invisible

On finite samples every irrelevant item can be added at once. In
general this joint property is exactly the condition for equality of
profiles to be a congruence for arbitrary unions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

/-- Every sample can be replaced by any sample with its profile,
simultaneously throughout an arbitrary collection. -/
def Stable (M : Set (Set X)) :=
  ∀ {A B : Set (Set X)}, profile M '' A = profile M '' B →
    profile M (⋃₀ A) = profile M (⋃₀ B)

theorem Complete.closed (h : Complete M) (S : Set X) :
    hull M (hull M S) = hull M S := same_hull (h S)

theorem Complete.represents (h : Complete M) :
    profile M S = profile M T ↔ hull M S = hull M T :=
  ⟨same_hull,fun e => (h S).symm.trans ((congrArg _ e).trans (h T))⟩

theorem Complete.enlarge (h : Complete M) (e : S ⊆ T) (l : T ⊆ hull M S) :
    profile M T = profile M S :=
  h.represents.mpr (Set.Subset.antisymm ((larger l).trans (h.closed _).le) (larger e))

theorem Complete.union_le (h : Complete M) :
    profile M (S ∪ T) = profile M T ↔ S ⊆ hull M T := by
  refine ⟨fun e => Set.subset_union_left.trans ((holds _ _).trans (same_hull e).le),
    fun g => h.enlarge Set.subset_union_right (Set.union_subset g (holds _ _))⟩

theorem Complete.lower (h : Complete M) (g : profile M '' A ⊆ profile M '' B) :
    hull M (⋃₀ A) ⊆ hull M (⋃₀ B) := by
  apply Set.Subset.trans _ (h.closed _).le
  apply larger
  apply Set.sUnion_subset
  intro S s
  obtain ⟨T,t,l⟩ := g ⟨S,s,rfl⟩
  exact (holds M S).trans ((same_hull l).ge.trans (larger (Set.subset_sUnion_of_mem t)))

theorem Complete.stable (h : Complete M) : Stable M := fun e =>
  h.represents.mpr (Set.Subset.antisymm (h.lower e.le) (h.lower e.ge))

theorem stable_iff : Stable M ↔ Complete M := by
  refine ⟨fun h S => ?_,Complete.stable⟩
  let A := insert S ((fun x => insert x S) '' hull M S)
  have e : profile M '' A = profile M '' {S} := by
    rw [Set.image_singleton]
    apply Set.ext
    intro U
    constructor
    · rintro ⟨T,rfl|⟨x,t,rfl⟩,rfl⟩
      · rfl
      exact t
    rintro rfl
    exact ⟨S,.inl rfl,rfl⟩
  have l : ⋃₀ A = hull M S := by
    refine Set.Subset.antisymm (Set.sUnion_subset ?_) ?_
    · rintro T (rfl|⟨x,t,rfl⟩)
      · exact holds _ _
      exact Set.insert_subset_iff.mpr ⟨t,holds _ _⟩
    exact fun x t => Set.mem_sUnion.mpr ⟨_,.inr ⟨x,t,rfl⟩,.inl rfl⟩
  have r := h e
  rwa [l,Set.sUnion_singleton] at r

theorem all_at_once :
    Complete M ↔ ∀ S T, S ⊆ T → T ⊆ hull M S → (T ∈ M ↔ S ∈ M) := by
  refine ⟨fun h _ _ e l => same_mark (h.enlarge e l),fun h S => profiles.mpr fun U => ?_⟩
  exact h _ _ (Set.union_subset ((holds _ _).trans Set.subset_union_left) Set.subset_union_right) (Set.union_subset
    (larger Set.subset_union_left) (Set.subset_union_right.trans (holds _ _)))

#print axioms Complete.closed
#print axioms Complete.represents
#print axioms Complete.enlarge
#print axioms Complete.union_le
#print axioms Complete.lower
#print axioms Complete.stable
#print axioms stable_iff
#print axioms all_at_once

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
