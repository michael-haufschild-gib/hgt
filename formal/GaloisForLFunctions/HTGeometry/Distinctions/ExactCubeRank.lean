import GaloisForLFunctions.HTGeometry.Distinctions.PuncturedCube

/-!
# The exact level where parallel distances fail

The two punctures can be detected by parallel distances only
when testing cubes of codimension two. This realizes the top
necessary rank for every finite ground set of size at least two.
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

theorem punctures_block (n : i ≠ j) (l : Aᶜ = {i,j}) :
    ¬Greedy (rooms (punctured I) A) := by
  have a : i ∉ A := (show i ∈ Aᶜ from l.ge (.inl rfl))
  have b : j ∉ A := (show j ∈ Aᶜ from l.ge (.inr rfl))
  have s : ({i} : Set I) ∈ rooms (punctured I) A :=
    punctured_room.mpr ⟨⟨i,a,rfl⟩,⟨j,b,n.symm⟩⟩
  have t : ({j} : Set I) ∈ rooms (punctured I) A :=
    punctured_room.mpr ⟨⟨j,b,rfl⟩,⟨i,a,n⟩⟩
  intro g
  obtain ⟨k,d,v⟩ := g _ s _ t (fun e => n (show i ∈ ({j} : Set I) from e.le rfl))
  have h : k = i ∨ k = j := by
    simp only [mem_toggle,Set.mem_singleton_iff] at d
    tauto
  obtain ⟨⟨_,_,p⟩,⟨y,w,r⟩⟩ := punctured_room.mp v
  rcases h with h|h
  · rw [h,toggle_same] at p
    exact p.elim
  rw [h,mem_toggle] at r
  rcases l.le w with e|e
  · subst y; simp [n] at r
  have b : y = j := e
  subst y
  simp [n.symm] at r

theorem punctured_level [Finite I] :
    ¬Isometric (rooms (punctured I) A) ↔ ∃ i j, i ≠ j ∧ Aᶜ = {i,j} := by
  rw [← distance]
  exact ⟨fun k => by obtain ⟨_,_,p⟩ := gap_iff.mp k; exact p.two_places,
    fun ⟨_,_,n,h⟩ => punctures_block n h⟩

theorem punctured_fails [Finite I] (n : i ≠ j) : ¬Independent (punctured I) :=
  fun p => punctures_block n (compl_compl _) (every_parallel p _)

#print axioms punctures_block
#print axioms punctured_level
#print axioms punctured_fails

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
