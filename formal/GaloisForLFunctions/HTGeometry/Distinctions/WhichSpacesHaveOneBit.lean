import GaloisForLFunctions.HTGeometry.Distinctions.ExactCriterionForItemDynamics
import Mathlib.Data.Set.Card

/-!
# Recognizing the geometries encoded by a single bit

The marked sets must be unions of closure classes. Every item outside a closure must change the bit on some extension. Together these are exact, even on arbitrary populations.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {c d : Set X → Set X} {N H : Set (Set X)}

/-- The three closure laws on samples. -/
def Closure (c : Set X → Set X) :=
  (∀ S, S ⊆ c S) ∧ Monotone c ∧ ∀ S, c (c S) = c S

def Fixed (c : Set X → Set X) := {S | c S = S}

/-- Representation of a geometry with a single bit, including
simultaneous replacement of any number of invisible additions. -/
def Encodes (c : Set X → Set X) (M : Set (Set X)) :=
  Complete M ∧ hull M = c

theorem Encodes.laws (h : Encodes c M) : Closure c := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨holds _,fun _ _ => larger,g.closed⟩

theorem Encodes.exact (h : Encodes c M) :
    profile M S = profile M T ↔ c S = c T := by
  rw [← h.2,h.1.represents]

theorem Closure.test (h : Closure c) :
    Encodes c M ↔ ∀ S T, profile M S = profile M T ↔ c S = c T := by
  refine ⟨fun l _ _ => l.exact,fun t => ?_⟩
  have e : hull M = c := by
    funext S
    apply Set.ext
    intro x
    change profile M (insert x S) = profile M S ↔ x ∈ c S
    rw [t]
    constructor
    · intro u
      exact u.le (h.1 _ (.inl rfl))
    intro b
    exact Set.Subset.antisymm ((h.2.1 (Set.insert_subset_iff.mpr ⟨b,h.1 _⟩)).trans
      (h.2.2 _).le) (h.2.1 (Set.subset_insert _ _))
  exact ⟨fun S => (t _ _).mpr (by rw [e,h.2.2]),e⟩

/-- The bit is determined by a mark on closed sets alone. -/
def Saturated (c : Set X → Set X) (M : Set (Set X)) :=
  ∀ S, c S ∈ M ↔ S ∈ M

theorem Encodes.saturated (h : Encodes c M) : Saturated c M :=
  fun S => same_mark (h.exact.mpr (h.laws.2.2 S))

theorem Closure.equal_union (h : Closure c) (q : c S = c T) (U : Set X) :
    c (S ∪ U) = c (T ∪ U) := by
  have l {S T : Set X} (e : c S = c T) : c (S ∪ U) ⊆ c (T ∪ U) := by
    have t : S ⊆ c (T ∪ U) := (h.1 _).trans (e.le.trans (h.2.1 Set.subset_union_left))
    exact (h.2.1 (Set.union_subset t (Set.subset_union_right.trans (h.1 _)))).trans
      (h.2.2 _).le
  exact Set.Subset.antisymm (l q) (l q.symm)

theorem Saturated.respects (h : Closure c) (l : Saturated c M) (e : c S = c T) :
    profile M S = profile M T := by
  apply profiles.mpr
  intro U
  rw [← l,← l (T ∪ U),h.equal_union e]

/-- Every missing item can be exposed after some extension of a sample. -/
def Separates (c : Set X → Set X) (M : Set (Set X)) :=
  ∀ S x, x ∉ c S → ∃ T, S ⊆ T ∧ ¬ (insert x T ∈ M ↔ T ∈ M)

theorem Encodes.separates (h : Encodes c M) : Separates c M := by
  intro S x n
  rw [← h.2,redundant] at n
  obtain ⟨T,b⟩ := not_forall.mp n
  exact ⟨T,Classical.byContradiction fun z => b (fun u => (z u).elim),
    fun p => b (fun _ => p)⟩

theorem encodes_iff :
    Encodes c M ↔ Closure c ∧ Saturated c M ∧ Separates c M := by
  refine ⟨fun h => ⟨h.laws,h.saturated,h.separates⟩,?_⟩
  rintro ⟨h,t,r⟩
  apply h.test.mpr
  intro S T
  refine ⟨fun e => ?_,t.respects h⟩
  have b (S) : hull M S ⊆ c S := by
    intro x v
    by_contra f
    obtain ⟨U,m,z⟩ := r S x f
    exact z (redundant.mp v U m)
  have l {S T} (u : profile M S = profile M T) : c S ⊆ c T := by
    have k := (holds M S).trans ((same_hull u).le.trans (b T))
    exact (h.2.1 k).trans (h.2.2 _).le
  exact Set.Subset.antisymm (l e) (l e.symm)

#print axioms Encodes.laws
#print axioms Encodes.exact
#print axioms Closure.test
#print axioms Encodes.saturated
#print axioms Closure.equal_union
#print axioms Saturated.respects
#print axioms Encodes.separates
#print axioms encodes_iff

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
