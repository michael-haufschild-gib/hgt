import GaloisForLFunctions.HTGeometry.Distinctions.DistanceOfTwoTests

/-!
# Exactly when a family of observations is a single reading

The original vectors of upper answers on all sets can be
replaced by one reading exactly when at every input some
fibre is included in all the others. The joint point report
is then the unique replacement up to its answer names.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

open Answers Answers.Simultaneous

def tuple (F : I → X → Y) (x : X) (i : I) := F i x

def readingsOf (F : I → X → Y) := Set.range fun i => read (F i)

def Smallest (F : I → X → Y) :=
  ∀ x, ∃ i, ∀ y, F i x = F i y → tuple F x = tuple F y

variable {F : I → X → Y}

theorem vector_at (h : answers u = vector (readingsOf F)) :
    x ∈ u.may A ↔ ∀ i, x ∈ (read (F i)).may A := by
  have e := represents.mp h A {x}
  rw [Set.singleton_subset_iff] at e
  rw [e]
  refine ⟨fun k i => Set.singleton_subset_iff.mp (k _ (Set.mem_range_self i)),?_⟩
  rintro k _ ⟨i,rfl⟩
  exact Set.singleton_subset_iff.mpr (k i)

theorem whole (h : answers u = vector (readingsOf F)) : u = read (tuple F) := by
  rw [← read_all u,information]
  intro x y
  rw [observe_same,same_point,vector_at h,funext_iff]
  exact forall_congr' fun _ => same_point.symm.trans equality

theorem must_attain (h : answers u = vector (readingsOf F)) : Smallest F := by
  intro x
  by_contra n
  let D := {y | tuple F x ≠ tuple F y}
  have t : x ∈ u.may D := by
    apply (vector_at h).mpr
    intro i
    by_contra m
    exact n ⟨i,fun y e => by_contra fun d => m (read_may.mpr ⟨y,e,d⟩)⟩
  rw [whole h] at t
  obtain ⟨_,e,k⟩ := read_may.mp t
  exact k e

theorem Smallest.sufficient (h : Smallest F) :
    answers (read (tuple F)) = vector (readingsOf F) := by
  apply represents.mpr
  intro A D
  constructor
  · rintro t _ ⟨i,rfl⟩ x k
    obtain ⟨y,e,m⟩ := read_may.mp (t k)
    exact read_may.mpr ⟨y,congrFun e i,m⟩
  intro t x k
  obtain ⟨i,l⟩ := h x
  obtain ⟨y,e,m⟩ := read_may.mp (t _ (Set.mem_range_self i) k)
  exact read_may.mpr ⟨y,l y e,m⟩

theorem by_inputs :
    (∃! u, answers u = vector (readingsOf F)) ↔ Smallest F :=
  ⟨fun ⟨_,h,_⟩ => must_attain h,fun h => ⟨_,h.sufficient,fun _ m => whole m⟩⟩

#print axioms vector_at
#print axioms whole
#print axioms must_attain
#print axioms Smallest.sufficient
#print axioms by_inputs

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
