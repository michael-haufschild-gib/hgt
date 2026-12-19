import GaloisForLFunctions.HTGeometry.Distinctions.RecordReadings

/-!
# From raw incidence to the unordered geometric exchange

Only the union map of the addresses in a record is used. Its first
collisions carry two minimal inverse images. Their alternatives recover
the entire joint family and the involution obtained by testing common
exclusions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

open UniformObservations.Exclusion
variable {X E Y : Type*} {C : Set (Set E)} {r : Set E}

def swapLoss (U : Set E → Set X) (A B : Set E) : Prop :=
  Critical U (U A) ∧ A ≠ B ∧ A ∈ inverseMin U (U A) ∧ B ∈ inverseMin U (U A)

theorem swapLoss.rev {U : Set E → Set X} {A B : Set E} (g : swapLoss U A B) :
    swapLoss U B A := by
  unfold swapLoss
  rw [g.2.2.2.1]
  exact ⟨g.1,g.2.1.symm,g.2.2.2,g.2.2.1⟩

def Geometry (U : Set E → Set X) (N : Set (Set E)) : Prop :=
  Flag N ∧
  (∀ s, Critical U s → ∃ A B, A ≠ B ∧ inverseMin U s = {A,B}) ∧
  ∃ h : Shared.Replaces N, ∀ A B, swapLoss U A B ↔
    ∃ a b, A = {a,b} ∧ ¬Touch N a b ∧ B = {c | c ∈ h.exchange s(a,b)}

theorem geometry_of_first {f : X → Y} (h : First f) :
    Geometry (pool (supports f)) (alternatives (pool (supports f))) := by
  change Geometry (extent (f := f)) (alternatives (extent (f := f)))
  rw [compatibility]
  refine ⟨flag f,fun s k => ?_,h.replaces,fun A B => ?_⟩
  · exact (h.only_squares.mp (critical_iff.mp k)).two
  exact h.flip_of_collision.symm.trans h.flip_iff

def observation (C : Set (Set E)) (r : Set E) := pool (addresses C r)

/-- Every original slot in the record is recovered as a separate address. -/
def Robust.locate (h : Robust C) (r : Set E) : r ≃ addresses C r :=
  Equiv.ofBijective (fun x => ⟨incident C x.val,x.val,x.property,rfl⟩)
    ⟨fun _ _ k => Subtype.ext (h.separates (congrArg Subtype.val k)),by
      rintro ⟨_,x,u,rfl⟩; exact ⟨⟨x,u⟩,rfl⟩⟩

theorem reported (h : Robust C) (A : Set r) (p : Place C) :
    p ∈ observation C r (h.locate r '' A) ↔ ∃ x ∈ A, x.val ∈ p.val := by
  constructor
  · rintro ⟨_,⟨x,u,rfl⟩,v⟩; exact ⟨x,u,v⟩
  rintro ⟨x,u,v⟩; exact ⟨_,⟨x,u,rfl⟩,v⟩

namespace Optimal
variable [Finite E] (o : Optimal C)
include o

theorem geometry (u : r ∈ C) (v : r.Nonempty) :
    Geometry (observation C r) (alternatives (observation C r)) := by
  obtain ⟨S,h,k⟩ := o.reading u v
  unfold observation
  rw [k]
  exact geometry_of_first h

theorem replaces (u : r ∈ C) (v : r.Nonempty) :
    Shared.Replaces (alternatives (observation C r)) :=
  (o.geometry u v).2.2.choose

theorem exchange (u : r ∈ C) (v : r.Nonempty) (A B : Set (addresses C r)) :
    swapLoss (observation C r) A B ↔ ∃ a b,
      A = {a,b} ∧ ¬Touch (alternatives (observation C r)) a b ∧
      B = {c | c ∈ (o.replaces u v).exchange s(a,b)} :=
  (o.geometry u v).2.2.choose_spec A B

theorem unique (u : r ∈ C) (v : r.Nonempty) {A B D : Set (addresses C r)}
    (i : swapLoss (observation C r) A B) (j : swapLoss (observation C r) A D) : B = D := by
  obtain ⟨P,Q,_,w⟩ := (o.geometry u v).2.1 _ i.1
  have k := i.2.2
  have l := j.2.2.2
  have f := i.2.1
  have g := j.2.1
  rw [w] at k l
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k l
  rcases k with ⟨t,m⟩
  rcases t with t|t <;> rcases m with m|m <;> rcases l with l|l <;>
    first | exact (f (t.trans m.symm)).elim | exact (g (t.trans l.symm)).elim |
      exact m.trans l.symm

end Optimal

#print axioms swapLoss.rev
#print axioms geometry_of_first
#print axioms Robust.locate
#print axioms reported
#print axioms Optimal.geometry
#print axioms Optimal.replaces
#print axioms Optimal.exchange
#print axioms Optimal.unique

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
