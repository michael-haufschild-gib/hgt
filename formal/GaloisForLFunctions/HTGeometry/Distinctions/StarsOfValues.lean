import GaloisForLFunctions.HTGeometry.Distinctions.TheSingleReading

/-!
# One-item traces are partitions into stars

At a centre of a star at least one single deletion
leads back to it. Every other vertex points up to a
centre by adding one available value. Several such
edges may end at the same centre.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


variable {h : Set Z → Set Z} {L₀ : Set Z}

def Stars (L₀ : Set Z) (h : Set Z → Set Z) :=
  ∀ U, (h U = U ∧ ∃ a ∈ L₀, a ∈ U ∧ h (U \ {a}) = U) ∨
    ∃ a ∈ L₀, a ∉ U ∧ h U = insert a U ∧ h (insert a U) = insert a U

theorem cube_edge (p : insert a V = insert a U) :
    V = insert a U ∨ V = U \ {a} := by
  by_cases k : a ∈ V
  · exact .inl ((Set.insert_eq_of_mem k).symm.trans p)
  refine .inr (Set.ext fun b => ⟨fun r => ?_,fun r => ?_⟩)
  · have t : b ∈ insert a U := p ▸ (.inr r : b ∈ insert a V)
    have s : b ≠ a := fun l => k (l ▸ r)
    exact ⟨t.resolve_left s,s⟩
  have t : b ∈ insert a V := p.symm ▸ (.inr r.1 : b ∈ insert a U)
  exact t.resolve_left r.2

theorem stars_iff :
    Stars L₀ h ↔ ∀ U, ∃ a ∈ L₀, Along h U a := by
  constructor
  · intro p U
    rcases p U with ⟨t,a,m,r,l⟩|⟨a,m,r,t,l⟩
    · refine ⟨a,m,fun V e => ?_⟩
      have n := Set.insert_eq_of_mem r
      rcases cube_edge e with rfl|rfl
      · rw [n,t]
      exact l.trans n.symm
    refine ⟨a,m,fun V e => ?_⟩
    rcases cube_edge e with rfl|rfl
    · exact l
    have s : U \ {a} = U :=
      Set.Subset.antisymm Set.sdiff_subset fun b v =>
        ⟨v,fun e => r ((Set.mem_singleton_iff.mp e) ▸ v)⟩
    rw [s,t]
  intro p U
  obtain ⟨a,m,l⟩ := p U
  by_cases r : a ∈ U
  · have e := Set.insert_eq_of_mem r
    exact .inl ⟨(l U rfl).trans e,a,m,r,(l _ Set.insert_sdiff_singleton).trans e⟩
  exact .inr ⟨a,m,r,l U rfl,l _ (Set.insert_eq_of_mem (Set.mem_insert _ _))⟩

theorem Available.stars (p : Available F T) (x : X) :
    Stars (Set.range fun i => F i x) (traceAt T x) := by
  apply stars_iff.mpr
  intro U
  obtain ⟨i,t⟩ := p.along x U
  exact ⟨_,⟨i,rfl⟩,t⟩

theorem Stars.idempotent (p : Stars L₀ h) (U) : h (h U) = h U := by
  rcases p U with ⟨m,_⟩|⟨_,_,_,m,l⟩
  · rw [m,m]
  rw [m,l]

#print axioms cube_edge
#print axioms stars_iff
#print axioms Available.stars
#print axioms Stars.idempotent

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
