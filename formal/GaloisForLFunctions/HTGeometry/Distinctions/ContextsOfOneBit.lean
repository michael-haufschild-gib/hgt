import GaloisForLFunctions.HTGeometry.Distinctions.ExactMapsOfTheMarks

/-!
# The geometry determined by one arbitrary bit

Two samples have the same profile if adding any context gives the same
bit. A site's membership in the hull means it can be added invisibly,
even in any larger sample.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

/-- The contexts in which a sample receives a mark. -/
def profile (M : Set (Set X)) (S : Set X) := {U | S ∪ U ∈ M}

/-- Adding a member of this set never makes an observable difference. -/
def hull (M : Set (Set X)) (S : Set X) :=
  {x | profile M (insert x S) = profile M S}

theorem profiles :
    profile M S = profile M T ↔ ∀ U, S ∪ U ∈ M ↔ T ∪ U ∈ M :=
  Set.ext_iff

theorem same_mark (h : profile M S = profile M T) : S ∈ M ↔ T ∈ M := by
  simpa only [Set.union_empty] using profiles.mp h ∅

theorem add_context (h : profile M S = profile M T) (U : Set X) :
    profile M (S ∪ U) = profile M (T ∪ U) := by
  apply profiles.mpr
  intro V
  rw [Set.union_assoc,Set.union_assoc,profiles.mp h]

theorem combine (h : profile M S = profile M T) (g : profile M U = profile M V) :
    profile M (S ∪ U) = profile M (T ∪ V) := by
  rw [add_context h,Set.union_comm T,add_context g,Set.union_comm]

theorem insert_context (h : profile M S = profile M T) (x : X) :
    profile M (insert x S) = profile M (insert x T) := by
  simpa only [Set.singleton_union] using combine (rfl : profile M {x} = profile M {x}) h

theorem holds (M : Set (Set X)) (S : Set X) : S ⊆ hull M S :=
  fun _ h => congrArg (profile M) (Set.insert_eq_of_mem h)

theorem redundant :
    x ∈ hull M S ↔ ∀ U, S ⊆ U → (insert x U ∈ M ↔ U ∈ M) := by
  constructor
  · intro e U b
    have k := profiles.mp e U
    rwa [Set.insert_union,Set.union_eq_right.mpr b] at k
  intro h
  apply profiles.mpr
  intro U
  rw [Set.insert_union]
  exact h _ Set.subset_union_left

theorem larger (h : S ⊆ T) : hull M S ⊆ hull M T :=
  fun _ e => redundant.mpr fun U b => redundant.mp e U (h.trans b)

theorem same_hull (h : profile M S = profile M T) : hull M S = hull M T := by
  apply Set.ext
  intro x
  simp only [hull,Set.mem_setOf_eq,insert_context h,h]

theorem finite_add (b : T.Finite) (g : T ⊆ hull M S) :
    profile M (T ∪ S) = profile M S := by
  induction T,b using Set.Finite.induction_on with
  | empty => rw [Set.empty_union]
  | @insert x T _ _ ih =>
    have l := ih (fun _ m => g (.inr m))
    rw [Set.insert_union,insert_context l]
    exact g (.inl rfl)

/-- All individually redundant additions can be made at once. -/
def Complete (M : Set (Set X)) := ∀ S, profile M (hull M S) = profile M S

theorem finite_complete [Finite X] (M : Set (Set X)) : Complete M := by
  intro S
  have e := finite_add (Set.toFinite (hull M S)) (Set.Subset.rfl : hull M S ⊆ hull M S)
  rw [Set.union_eq_self_of_subset_right (holds M S)] at e
  exact e

#print axioms profiles
#print axioms same_mark
#print axioms add_context
#print axioms combine
#print axioms insert_context
#print axioms holds
#print axioms redundant
#print axioms larger
#print axioms same_hull
#print axioms finite_add
#print axioms finite_complete

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
