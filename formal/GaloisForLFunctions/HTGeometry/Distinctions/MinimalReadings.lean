import GaloisForLFunctions.HTGeometry.Distinctions.RawRecords

/-!
# Which portions can give minimal information?

A collection of places is a minimal detector of some integer
difference precisely when every pattern on those places occurs.
Equivalently, on some nonempty population every answer is uncertain
on omission. Then the entire population has the same property.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

abbrev readAt (C : Set (Set I)) (i : I) := Setoid.comap (Subtype.val : C → Set I) (entry i)
theorem readAt_narrow (C : Set (Set I)) (i : A) : Narrow (readAt C i.val) :=
  fun _ _ _ => small i _ _ _

theorem all_branch (s : A ∈ shattered C) : Branches (readAt C) A Set.univ := by
  intro x _ i
  obtain ⟨T,t,k⟩ := s (toggle {i.val} x.val)
  refine ⟨⟨T,t⟩,Set.mem_univ _,?_,?_⟩
  · rintro j ⟨a,n⟩
    change entry j x.val T
    apply entry_at.mpr
    rw [match_iff.mp k _ a,mem_toggle,Set.mem_singleton_iff]
    change j ≠ i.val at n
    tauto
  change ¬entry i.val x.val T
  rw [entry_at,match_iff.mp k _ i.property,mem_toggle,Set.mem_singleton_iff]
  tauto

theorem of_core [Finite A] (x : C) (p : x ∈ core (readAt C) A) : A ∈ shattered C := by
  intro S
  let D : Set A := {i | ¬entry i.val x.val S}
  obtain ⟨y,_,e⟩ := (greatest _ _).1.realize p (Set.toFinite D)
  refine ⟨_,y.property,fun j k => ?_⟩
  have v : (¬entry j x.val y.val) ↔ ¬entry j x.val S := Set.ext_iff.mp e ⟨j,k⟩
  exact (Maps.narrow_triangle (small (A := A) ⟨j,k⟩) x.val S y.val).mpr
    (not_iff_not.mp v).symm

theorem core_iff [Finite A] :
    (core (readAt C) A).Nonempty ↔ A ∈ shattered C := by
  refine ⟨fun ⟨x,p⟩ => of_core x p,fun s => ?_⟩
  obtain ⟨T,t,_⟩ := s ∅
  exact ⟨⟨T,t⟩,Set.univ,all_branch s,Set.mem_univ _⟩

theorem no_selection [Finite A] (x : C) :
    x ∈ core (readAt C) A ↔ A ∈ shattered C :=
  ⟨of_core x,fun s => ⟨Set.univ,all_branch s,Set.mem_univ _⟩⟩

theorem detects_iff_shattered [Fintype C] [Finite A] :
    (∃ w : C → ℤ, Essential (readAt C) w A) ↔ A ∈ shattered C := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨x,k⟩ := h.1
    exact of_core x (h.persists k)
  intro t
  obtain ⟨S,p,_⟩ := t ∅
  haveI : Nonempty C := ⟨⟨S,p⟩⟩
  exact (population_iff (readAt_narrow C)).mpr (all_branch t)

theorem undecidable_iff_shattered [Finite A] :
    (C.Nonempty ∧ ∃ P, Needs (readAt C) A P) ↔ A ∈ shattered C := by
  constructor
  · rintro ⟨⟨T,t⟩,_,p⟩
    exact of_core ⟨T,t⟩ ⟨Set.univ,p.branches,Set.mem_univ _⟩
  intro k
  obtain ⟨S,p,_⟩ := k ∅
  let x : C := ⟨S,p⟩
  refine ⟨⟨S,p⟩,(truth_exists (readAt_narrow C) x).mpr fun D => ?_⟩
  obtain ⟨y,_,v⟩ := (all_branch k).realize (Set.mem_univ x) (Set.toFinite D)
  exact ⟨y,v⟩

theorem raw_system [Finite A] (s : A ∈ shattered C) (x : C) :
    Experiments.System (reports (readAt C) A x (evenEvent (readAt C) A x)) := by
  rw [(all_branch s).report (Set.mem_univ x)]
  exact Experiments.even_system _

theorem canonical [Finite A] (s : A ∈ shattered C) (x : C) {P : Set C}
    (w : Needs (readAt C) A P) :
    reports (readAt C) A x P = evenReports A ∧
      Experiments.System (reports (readAt C) A x P) := by
  have m := w.reports_eq (w.decode x (readAt_narrow C))
  have t := raw_system s x
  rw [(all_branch s).report (Set.mem_univ x)] at t
  exact ⟨m,by rw [m]; exact t⟩

#print axioms all_branch
#print axioms core_iff
#print axioms no_selection
#print axioms detects_iff_shattered
#print axioms undecidable_iff_shattered
#print axioms raw_system
#print axioms canonical

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
