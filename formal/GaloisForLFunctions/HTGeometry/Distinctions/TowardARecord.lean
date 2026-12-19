import GaloisForLFunctions.HTGeometry.Distinctions.SlicesOfCubes

/-!
# One step toward a target record

Choose a minimal nonempty change toward the target. In the
face on these places there are only the two endpoint records.
An independently realizable variable answer has an edge there,
forcing those endpoints to be neighbors.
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

def Greedy (C : Set (Set I)) :=
  ∀ S ∈ C, ∀ T ∈ C, S ≠ T → ∃ i ∈ toggle T S, toggle {i} S ∈ C

def AllParallel (C : Set (Set I)) := ∀ A, Greedy (rooms C A)

theorem varies (a : S ∈ C) (b : T ∈ C) (d : i ∈ toggle T S) : {i} ∈ shattered C := by
  intro U
  by_cases e : i ∈ S ↔ i ∈ U
  · exact ⟨S,a,(bit_face _ _ _).mpr e⟩
  rw [mem_toggle] at d
  exact ⟨T,b,(bit_face _ _ _).mpr (by tauto)⟩

theorem edge (p : Independent C) (a : S ∈ C) (b : T ∈ C)
    (d : i ∈ toggle T S) : ∃ V ∈ C, toggle {i} V ∈ C := by
  obtain ⟨V,v⟩ := has_room.mp (p (varies a b d))
  exact ⟨_,contains v,room_iff.mp v _ (by rw [return_diff])⟩

theorem differing (n : S ≠ T) : (toggle T S).Nonempty := by
  by_contra h
  exact n (Set.ext fun i => Iff.symm (by_contra fun t => h ⟨i,t⟩))

theorem neighbor (p : Independent C) (a : S ∈ C) (b : T ∈ C) (n : S ≠ T)
    (h : ∀ V ∈ C, V = S ∨ V = T) : ∃ i ∈ toggle T S, toggle {i} S ∈ C := by
  obtain ⟨i,d⟩ := differing n
  obtain ⟨V,v,r⟩ := edge p a b d
  refine ⟨i,d,?_⟩
  rcases h V v with l|l
  · rw [← l]; exact r
  have e := (h _ r).resolve_right (fun f => changed_bit i V (f.trans l.symm))
  rw [← e,toggle_twice]
  exact v

theorem greedy [Finite I] (p : Independent C) : Greedy C := by
  intro S a T b n
  let M := {D | ∃ U ∈ C, S ≠ U ∧ D = toggle U S ∧ D ⊆ toggle T S}
  have t : toggle T S ∈ M := ⟨T,b,n,rfl,Set.Subset.rfl⟩
  obtain ⟨_,⟨U,u,k,rfl,l⟩,r⟩ := (Set.toFinite M).exists_minimal ⟨_,t⟩
  let P := face C (toggle U S)ᶜ S
  have h : Independent P := face_inherits p (Set.toFinite _) S
  have c : S ∈ P := ⟨a,fun _ _ => (entry _).refl _⟩
  have d : U ∈ P := ⟨u,match_toggle.mpr Set.Subset.rfl⟩
  have f : ∀ V ∈ P, V = S ∨ V = U := by
    rintro V ⟨v,g⟩
    by_cases e : S = V
    · exact Or.inl e.symm
    have j := match_toggle.mp g
    have q := r (show toggle V S ∈ M from ⟨_,v,e,rfl,j.trans l⟩) j
    have z := congrArg (fun D => toggle D S) (Set.Subset.antisymm j q)
    exact Or.inr (by simpa only [return_diff] using z)
  obtain ⟨i,y,z⟩ := neighbor h c d k f
  exact ⟨i,l y,z.1⟩

theorem every_parallel [Finite I] (p : Independent C) : AllParallel C :=
  fun A => greedy (parallel p A)

#print axioms varies
#print axioms edge
#print axioms differing
#print axioms neighbor
#print axioms greedy
#print axioms every_parallel

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
