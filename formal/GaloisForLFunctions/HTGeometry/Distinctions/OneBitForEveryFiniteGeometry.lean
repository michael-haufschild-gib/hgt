import GaloisForLFunctions.HTGeometry.Distinctions.ForcedChangesOfColour

/-!
# Canonical bit for every finite closure geometry

Take the parity of the number of closed supersets. The sets of closed supersets at a forced step differ by exactly one element, hence the two colours differ. No restriction on a finite geometry beyond the three closure laws is necessary.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {c d : Set X → Set X} {N H : Set (Set X)}

/-- The closed supersets of a sample. -/
def above (c : Set X → Set X) (S : Set X) := {T ∈ Fixed c | S ⊆ T}

theorem Closure.above (h : Closure c) (S : Set X) :
    Pool.above c (c S) = Pool.above c S := by
  apply Set.ext
  intro U
  exact ⟨fun p => ⟨p.1,(h.1 S).trans p.2⟩,fun p =>
    ⟨p.1,(h.2.1 p.2).trans (show c U = U from p.1).le⟩⟩

theorem Next.above (t : Next c S T) :
    Pool.above c S = insert S (Pool.above c T) := by
  apply Set.ext
  intro V
  constructor
  · intro v
    by_cases b : V = S
    · exact .inl b
    exact .inr ⟨v.1,t.2.2.2 V v.1 ⟨v.2,fun h => b (Set.Subset.antisymm h v.2)⟩⟩
  rintro (rfl|w)
  · exact ⟨t.1,Set.Subset.rfl⟩
  exact ⟨w.1,t.2.2.1.1.trans w.2⟩

theorem Next.one_more (l : (Fixed c).Finite) (t : Next c S T) :
    (Pool.above c S).ncard = (Pool.above c T).ncard + 1 := by
  have n : S ∉ Pool.above c T := fun u => t.2.2.1.2 u.2
  rw [t.above,Set.ncard_insert_of_notMem n (l.subset fun _ r => r.1)]

/-- Mark a sample with an odd number of closed supersets. -/
def canonical (c : Set X → Set X) := {S | ¬ Even (above c S).ncard}

theorem canonical_iff (l : (Fixed c).Finite) :
    Encodes c (canonical c) ↔ Closure c := by
  refine ⟨Encodes.laws,fun h => (finite_step_test l).mpr ⟨h,?_,?_⟩⟩
  · intro S
    simp only [canonical,Set.mem_setOf_eq,h.above]
  intro S T p
  simp only [canonical,Set.mem_setOf_eq,p.one_more l,Nat.even_add_one]

theorem all_finite_geometries [Finite X] (c : Set X → Set X) :
    (∃ M, hull M = c) ↔
      (∀ S, S ⊆ c S) ∧ Monotone c ∧ ∀ S, c (c S) = c S := by
  constructor
  · rintro ⟨M,rfl⟩
    exact ⟨holds _,fun _ _ => larger,(finite_complete M).closed⟩
  exact fun h => ⟨_,((canonical_iff (Set.toFinite _)).mpr h).2⟩

theorem canonical_hull [Finite X] (c : Set X → Set X) :
    hull (canonical c) = c ↔ Closure c :=
  ⟨fun h => (all_finite_geometries c).mp ⟨_,h⟩,
    fun h => ((canonical_iff (Set.toFinite _)).mpr h).2⟩

#print axioms Closure.above
#print axioms Next.above
#print axioms Next.one_more
#print axioms canonical_iff
#print axioms all_finite_geometries
#print axioms canonical_hull

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
