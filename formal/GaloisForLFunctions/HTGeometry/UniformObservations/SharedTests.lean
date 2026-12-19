import GaloisForLFunctions.HTGeometry.UniformObservations.Swap

/-!
# Recovering a rectangle from single detections

A test sees all alternatives touching both ends of an exclusion.
It reports whether it sees exactly one member of a proposed set.
A replacement for a compatible pair must reproduce those reports,
including the unrestricted report. Its members must be compatible
with one another and exclude both old alternatives. No size is given.
Every such replacement consists of all the common blockers.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared

variable {E : Type*} {N : Set (Set E)} {x y z a b : E} {D S : Set E}

def Single (D S : Set E) : Prop := ∃! a, a ∈ S ∧ a ∈ D

def Same (N : Set (Set E)) (S T : Set E) : Prop :=
  (Single Set.univ S ↔ Single Set.univ T) ∧ ∀ l : Link N, Single l.line S ↔ Single l.line T

structure Replacement (N : Set (Set E)) (x y : E) (S : Set E) : Prop where
  present : S.Nonempty
  joint : Compatible N S
  blocks : ∀ a ∈ S, Touch N x a ∧ Touch N a y
  reads : Same N {x,y} S

def Replaces (N : Set (Set E)) : Prop := ∀ ⦃x y⦄, ¬ Touch N x y → ∃ S, Replacement N x y S

theorem compatible_pair (n : ¬ Touch N x y) : Compatible N {x,y} := by
  intro i hi j hj t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    first | rfl | exact (n t).elim | exact (n t.flip).elim

theorem single_pair (n : x ≠ y) : Single D {x,y} ↔ ¬ (x ∈ D ↔ y ∈ D) := by
  classical
  constructor
  · rintro ⟨a,⟨ha,h⟩,u⟩ e
    have hx : x ∈ D := by
      rcases Set.mem_insert_iff.mp ha with rfl|q
      · exact h
      exact e.mpr ((Set.mem_singleton_iff.mp q) ▸ h)
    exact n ((u _ ⟨by simp,hx⟩).trans (u _ ⟨by simp,e.mp hx⟩).symm)
  intro h
  by_cases v : x ∈ D
  · refine ⟨x,⟨by simp,v⟩,fun a ha => ?_⟩
    exact (Set.mem_insert_iff.mp ha.1).resolve_right (fun w =>
      h (iff_of_true v ((Set.mem_singleton_iff.mp w) ▸ ha.2)))
  have w : y ∈ D := by_contra fun t => h (iff_of_false v t)
  refine ⟨y,⟨by simp,w⟩,fun a ha => ?_⟩
  exact Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp ha.1).resolve_left
    (fun e => v (e ▸ ha.2)))

theorem single_end (s : Compatible N S) (l : Link N) (h : l.src ∈ S) :
    Single l.line S :=
  ⟨l.src,⟨h,l.src_mem⟩,fun _ p => s p.1 h p.2.1.flip⟩

namespace Replacement

variable (v : Replacement N x y S) (n : ¬ Touch N x y)
include v n

theorem multiple (a : E) : ∃ b ∈ S, b ≠ a := by
  classical
  by_contra miss
  obtain ⟨b,u⟩ := v.present
  have all (c) (h : c ∈ S) : c = a := by_contra fun t => miss ⟨c,h,t⟩
  have t := v.reads.1.mpr ⟨b,⟨u,Set.mem_univ _⟩,fun c p => (all c p.1).trans (all b u).symm⟩
  exact (single_pair (fun e => n (.inl e))).mp t (iff_of_true (Set.mem_univ _) (Set.mem_univ _))

/-- A missing blocker has to touch a chosen one. Testing this new
exclusion sees both old alternatives and exactly one replacement. -/
theorem exhaustive (xz : Touch N x z) (zy : Touch N z y) : z ∈ S := by
  by_contra miss
  let l : Link N := ⟨x,z,fun e => n (e.symm ▸ zy),xz⟩
  obtain ⟨a,⟨ha,h⟩,_⟩ := (v.reads.2 l).mp
    (single_end (compatible_pair n) l (by change x ∈ ({x,y} : Set E); simp))
  let k : Link N := ⟨a,z,fun e => miss (e ▸ ha),h.2.flip⟩
  have t := (v.reads.2 k).mpr (single_end v.joint k ha)
  have p := v.blocks a ha
  exact (single_pair (fun e => n (.inl e))).mp t
    (iff_of_true ⟨p.1.flip,xz.flip⟩ ⟨p.2,zy⟩)

theorem determined : S = {z | Touch N x z ∧ Touch N z y} :=
  Set.ext fun z => ⟨v.blocks z,fun h => v.exhaustive n h.1 h.2⟩

end Replacement

namespace Replaces

variable (h : Replaces N)
include h

theorem connected : Connected N := by
  intro x y
  by_cases t : Touch N x y
  · exact Relation.ReflTransGen.single t
  obtain ⟨_,v⟩ := h t
  obtain ⟨a,u⟩ := v.present
  have k := v.blocks a u
  exact (Relation.ReflTransGen.single k.1).tail k.2

theorem noDiamond : NoDiamond N := by
  intro x y a b n xa ay xb by' t
  obtain ⟨_,v⟩ := h n
  exact v.joint (v.exhaustive n xa ay) (v.exhaustive n xb by') t

theorem squares : LocalTests.Squares N := by
  intro x a y _ _ n
  obtain ⟨_,v⟩ := h n
  obtain ⟨b,u,k⟩ := v.multiple n a
  exact ⟨b,k,v.blocks b u⟩

/-- A third compatible neighbour makes the test through the shared
blocker see exactly one replacement but neither original alternative. -/
theorem noClaw : NoClaw N := by
  intro o x y z ox oy oz
  by_contra c
  have n : ¬ Touch N x y := fun t => c (.inl t)
  have u : ¬ Touch N z x := fun t => c (.inr (.inr t.flip))
  have w : ¬ Touch N z y := fun t => c (.inr (.inl t.flip))
  obtain ⟨S,v⟩ := h n
  let l : Link N := ⟨o,z,fun e => u (e ▸ ox),oz⟩
  have t := (v.reads.2 l).mpr (single_end v.joint l (v.exhaustive n ox.flip oy))
  exact (single_pair (fun e => n (.inl e))).mp t
    (iff_of_false (fun p => u p.2) (fun p => w p.2))

theorem rectangle : ∃ m, Binary.Responds N m :=
  (Binary.exists_iff _).mpr ⟨h.connected,h.noClaw,h.noDiamond,h.squares⟩

end Replaces

#print axioms Replacement.multiple
#print axioms Replacement.determined
#print axioms Replaces.noClaw
#print axioms Replaces.rectangle

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared
