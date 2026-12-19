import GaloisForLFunctions.HTGeometry.Distinctions.RecoveryOfReadings
import GaloisForLFunctions.HTGeometry.Distinctions.EndpointsOfAStep
import GaloisForLFunctions.HTGeometry.Distinctions.ElementaryCompatibility

/-!
# Reading which inputs survive a regional erasure

The reading sends a point to the least retained region
containing it. All inputs in the given region are confused,
all other inputs remain distinguishable.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

def blur (D : Set X) := observation (forget D)

theorem blur_read (D : Set X) : read (blur D) = forget D := read_all _

theorem blur_eq :
    blur D x = blur D y ↔ x = y ∨ x ∈ D ∧ y ∈ D := by
  rw [blur,observe_same,same_point]
  change x ∈ flatten D {y} ↔ _
  by_cases n : y ∈ D
  · have d : ¬Disjoint ({y} : Set X) D :=
      fun a => Set.disjoint_left.mp a (Set.mem_singleton y) n
    rw [flatten,if_neg d,and_iff_left n]
    exact Iff.rfl
  have d : Disjoint ({y} : Set X) D :=
    Set.disjoint_left.mpr fun _ t => (Set.mem_singleton_iff.mp t).symm ▸ n
  rw [flatten,if_pos d,iff_false_intro n,and_false,or_false]
  exact Iff.rfl

theorem blur_pair :
    forget ({x,y} : Set X) ≤ read f ↔ f x = f y := by
  rw [← blur_read,read_order]
  refine ⟨fun t => t _ _ (blur_eq.mpr (.inr ⟨.inl rfl,.inr rfl⟩)),fun t a b l => ?_⟩
  rcases blur_eq.mp l with rfl|⟨h,k⟩
  · rfl
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h k
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> first | rfl | exact t | exact t.symm

theorem pair_is_first (n : x ≠ y) : IsAtom (forget ({x,y} : Set X)) := by
  have t : ({x} : Set X) ≠ {y} :=
    fun e => n (Set.mem_singleton_iff.mp (e ▸ (Set.mem_singleton x) : x ∈ ({y} : Set X)))
  rw [← Set.singleton_union]
  exact pair_loss (Set.isAtom_singleton _) (Set.isAtom_singleton _) t

theorem first_is_pair (k : IsAtom u) :
    ∃ x y : X, x ≠ y ∧ u = forget {x,y} := by
  obtain ⟨p,q,a,b,n,rfl⟩ := minimal.mp k
  obtain ⟨x,rfl⟩ := Set.isAtom_iff.mp a
  obtain ⟨y,rfl⟩ := Set.isAtom_iff.mp b
  exact ⟨x,y,fun e => n (by rw [e]),congrArg forget Set.singleton_union⟩

#print axioms blur_read
#print axioms blur_eq
#print axioms blur_pair
#print axioms pair_is_first
#print axioms first_is_pair

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
