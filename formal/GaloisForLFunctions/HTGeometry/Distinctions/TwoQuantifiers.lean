import GaloisForLFunctions.HTGeometry.Distinctions.SlicesOfCubes

/-!
# Two ways of forgetting an answer

Vary the omitted places. The retained assignment can have
some completion, or every completion can be required. These
are dual operations on one and the same family of records.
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

variable {E F L M N P Q : Set I}

def possible (C : Set (Set I)) (A : Set I) := (rooms Cᶜ A)ᶜ

theorem possible_iff :
    S ∈ possible C A ↔ ∃ T ∈ C, T ∈ block entry Aᶜ S := by
  constructor
  · intro h
    by_contra k
    exact h (fun T t u => k ⟨T,u,t⟩)
  rintro ⟨T,t,m⟩ h
  exact h m t

theorem possible_empty (C : Set (Set I)) : possible C ∅ = C := by
  rw [possible,rooms_empty,compl_compl]

theorem merge (C : Set (Set I)) (A B : Set I) :
    possible (possible C A) B = possible C (A ∪ B) := by
  simp only [possible,compl_compl,join]

theorem slides (s : S ∈ possible C A) (t : T ∈ block entry Aᶜ S) :
    T ∈ possible C A := by
  obtain ⟨U,u,v⟩ := possible_iff.mp s
  exact possible_iff.mpr ⟨U,u,fun _ h => (entry _).trans ((entry _).symm (t _ h)) (v _ h)⟩

theorem possible_preserves (h : Independent C) (A : Set I) : Independent (possible C A) :=
  (parallel h.flip A).flip

theorem project_universal (C : Set (Set I)) (A B : Set I) :
    possible (rooms C A) B = possible (rooms C A) (B \ A) := by
  ext S
  rw [possible_iff,possible_iff]
  constructor
  · rintro ⟨T,t,k⟩
    refine ⟨_,anchor t (patch_out A T S),?_⟩
    intro i n
    by_cases a : i ∈ A
    · exact patch_in _ _ _ _ a
    exact (entry _).trans (k _ (fun u => n ⟨u,a⟩)) (patch_out _ _ _ _ a)
  exact fun ⟨T,t,k⟩ => ⟨T,t,fun _ b => k _ (fun v => b v.1)⟩

theorem universal_project (C : Set (Set I)) (A B : Set I) :
    rooms (possible C B) A = rooms (possible C B) (A \ B) := by
  have t := congrArg compl (project_universal Cᶜ B A)
  simpa only [possible,compl_compl] using t

#print axioms possible_iff
#print axioms possible_empty
#print axioms merge
#print axioms slides
#print axioms possible_preserves
#print axioms project_universal
#print axioms universal_project

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
