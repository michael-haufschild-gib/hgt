import GaloisForLFunctions.HTGeometry.Distinctions.ParityOfMarkedSupersets

/-!
# The exact interval of spectra representing a closure geometry

Every closed set with a least larger closed set is required in the parity spectrum. Every other closed set is optional. This identifies both the unique cheapest and the unique most expensive mark on the same geometry.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

namespace BinaryRank

open Finset

variable {X Y I J : Type*} {x : X} {S T U : Set X} {M N A B : Set (Set X)}
  {P Q : Finset (Set (Set X))} {f : I → Set (Set X)} {R : Finset I}
  {i j : I} {w v : I → ZMod 2}

variable {c : Set X → Set X}

/-- A closed sample which has a least proper closed enlargement. -/
def compulsory (c : Set X → Set X) := {S | ∃ T, Next c S T}

variable [Fintype X]

theorem dual_closed (M : Set (Set X)) : dual M ⊆ Fixed (hull M) := by
  intro S s
  exact Set.Subset.antisymm (fun _ h => hull_test.mp h S s Set.Subset.rfl) (holds _ _)

theorem must_appear (M : Set (Set X)) : compulsory (hull M) ⊆ dual M := by
  rintro S ⟨T,t⟩
  obtain ⟨x,p,n⟩ := Set.not_subset.mp t.2.2.1.2
  have y : x ∉ hull M S := by rwa [show hull M S = S from t.1]
  by_contra z
  apply y
  refine hull_test.mpr (fun U u l => t.2.2.2 _ (dual_closed M u) ⟨l,?_⟩ p)
  exact fun b => z ((Set.Subset.antisymm b l) ▸ u)

theorem from_between (a : Closure c) (p : compulsory c ⊆ dual M) (u : dual M ⊆ Fixed c) :
    hull M = c := by
  funext S
  apply Set.ext
  intro x
  rw [hull_test]
  constructor
  · intro h
    by_contra n
    obtain ⟨T,U,l,b,_,t⟩ := finite_steps a (Set.toFinite _) S x n
    exact b (h T (p ⟨U,t⟩) l)
  intro b T k q
  exact (show c T = T from u k).le (a.2.1 q b)

/-- Freedom to choose a mark is exactly an interval of supports. -/
theorem mark_interval (c : Set X → Set X) (M : Set (Set X)) :
    hull M = c ↔ Closure c ∧ compulsory c ⊆ dual M ∧ dual M ⊆ Fixed c := by
  refine ⟨?_,fun ⟨a,p,u⟩ => from_between a p u⟩
  rintro rfl
  exact ⟨⟨holds _,fun _ _ => larger,(finite_complete M).closed⟩,must_appear _,dual_closed _⟩

theorem whole_support (c : Set X → Set X) : canonical c = dual (Fixed c) := by
  apply Set.ext
  intro S
  rw [dual_iff]
  rfl

omit [Fintype X] in
theorem base (c : Set X → Set X) : compulsory c ⊆ Fixed c :=
  fun _ h => h.elim (fun _ p => p.1)

theorem smallest (c : Set X → Set X) :
    hull (dual (compulsory c)) = c ↔ Closure c := by
  rw [mark_interval,dual_twice]
  exact ⟨And.left,fun h => ⟨h,Set.Subset.rfl,base c⟩⟩

theorem costs (M : Set (Set X)) :
    cost (dual (compulsory (hull M))) ≤ cost M ∧ cost M ≤ cost (canonical (hull M)) := by
  rw [whole_support,count_dual,count_dual,count_dual,dual_twice,dual_twice]
  exact ⟨Set.ncard_le_ncard (must_appear M),Set.ncard_le_ncard (dual_closed M)⟩

theorem smaller_unique (M : Set (Set X)) :
    cost (dual (compulsory (hull M))) = cost M ↔ dual (compulsory (hull M)) = M := by
  refine ⟨fun t => ?_,fun t => congrArg cost t⟩
  rw [count_dual,count_dual,dual_twice] at t
  have e := Set.eq_of_subset_of_ncard_le (must_appear M) t.ge
  rw [e,dual_twice]

theorem larger_unique (M : Set (Set X)) :
    cost M = cost (canonical (hull M)) ↔ M = canonical (hull M) := by
  refine ⟨fun t => ?_,fun t => congrArg cost t⟩
  rw [whole_support,count_dual,count_dual,dual_twice] at t
  have e := Set.eq_of_subset_of_ncard_le (dual_closed M) t.ge
  rw [whole_support,← e,dual_twice]

#print axioms dual_closed
#print axioms must_appear
#print axioms from_between
#print axioms mark_interval
#print axioms whole_support
#print axioms base
#print axioms smallest
#print axioms costs
#print axioms smaller_unique
#print axioms larger_unique

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
