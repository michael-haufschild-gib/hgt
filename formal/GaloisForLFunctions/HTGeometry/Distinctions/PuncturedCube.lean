import GaloisForLFunctions.HTGeometry.Distinctions.AntipodalGaps

/-!
# Remove two opposite vertices

For this family, a parallel cube exists exactly when both values
occur among the fixed places. A shortest path can be missing
only if there are exactly two such places.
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

def punctured (I : Type*) := {S : Set I | S.Nonempty ∧ Sᶜ.Nonempty}

theorem punctured_room :
    S ∈ rooms (punctured I) A ↔ (∃ i ∉ A, i ∈ S) ∧ (∃ j ∉ A, j ∉ S) := by
  constructor
  · intro t
    obtain ⟨i,m⟩ := (t (patch_out A S ∅)).1
    obtain ⟨j,n⟩ := (t (patch_out A S Set.univ)).2
    have h : i ∈ S ∧ i ∉ A := by simpa [patch] using m
    have k : j ∉ A := fun a => n (Or.inr ⟨trivial,a⟩)
    exact ⟨⟨_,h.2,h.1⟩,⟨_,k,fun l => n (Or.inl ⟨l,k⟩)⟩⟩
  rintro ⟨⟨i,a,s⟩,⟨j,b,t⟩⟩ T h
  exact ⟨⟨_,(match_iff.mp h _ a).mpr s⟩,⟨j,fun k => t ((match_iff.mp h _ b).mp k)⟩⟩

theorem Gap.no_step (p : Gap C S T) (d : i ∈ toggle T S) : toggle {i} S ∉ C := by
  intro v
  have e := (p.2.2.2.1 _ v (by rw [return_diff]; exact Set.singleton_subset_iff.mpr d)).resolve_left
    (changed_bit i S)
  apply p.2.2.2.2
  rw [← e,return_diff]
  exact Set.subsingleton_singleton

theorem Gap.rare (p : Gap (rooms (punctured I) A) S T)
    (d : i ∈ toggle T S) (l : j ∉ A) (n : j ≠ i) : ¬(j ∈ S ↔ i ∈ S) := by
  intro e
  apply p.no_step d
  apply punctured_room.mpr
  have a := p.outside d
  have b : j ∈ toggle {i} S ↔ j ∈ S := by simp [mem_toggle,n]
  have c : i ∈ toggle {i} S ↔ i ∉ S := by simp [mem_toggle]
  by_cases h : i ∈ S
  · exact ⟨⟨_,l,b.mpr (e.mpr h)⟩,⟨_,a,fun x => (c.mp x) h⟩⟩
  exact ⟨⟨_,a,c.mpr h⟩,⟨_,l,fun x => h (e.mp (b.mp x))⟩⟩

theorem Gap.two_places (p : Gap (rooms (punctured I) A) S T) :
    ∃ i j, i ≠ j ∧ Aᶜ = {i,j} := by
  have h : ∃ i ∈ toggle T S, ∃ j ∈ toggle T S, i ≠ j := by_contra
    fun z => p.2.2.2.2 (fun _ l _ r => by_contra fun t => z ⟨_,l,_,r,t⟩)
  obtain ⟨i,b,j,d,n⟩ := h
  refine ⟨i,j,n,Set.Subset.antisymm ?_ (Set.pair_subset_iff.mpr ⟨p.outside b,p.outside d⟩)⟩
  intro k l
  by_contra q
  have u := p.rare b l (fun e : k = i => q (Or.inl e))
  have v := p.rare d l (fun e : k = j => q (Or.inr e))
  have r := p.rare b (p.outside d) n.symm
  tauto

#print axioms punctured_room
#print axioms Gap.no_step
#print axioms Gap.rare
#print axioms Gap.two_places

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
