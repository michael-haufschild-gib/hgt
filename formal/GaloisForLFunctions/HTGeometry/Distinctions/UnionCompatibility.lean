import GaloisForLFunctions.HTGeometry.Distinctions.UnionLoss

/-!
# Compatibility is determined by information loss

Every collection is testable by the union map alone. It is jointly
realisable if and only if every nonsingleton subcollection loses
its identity under union. In particular this test requires neither
a pairing of alternatives nor an observation with only two answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open UniformObservations.Exclusion

variable {X Y : Type*} {f : X → Y} {a b : Move f} {s t : Set X}

private theorem fork_bounds (g : Touch (joint f) a b) :
    (extent {a,b}).Finite ∧ (extent {a,b}).ncard ≤ 3 ∧
      ∃ c d, ∀ x ∈ extent {a,b}, f x = c ∨ f x = d := by
  obtain ⟨w,x,u,v⟩ := touch_iff.mp g
  have r := (Move.same_at u v).mp w
  have s : extent {a,b} = {x,a.turn x,b.turn x} := by
    rw [extent_pair,Move.site u,Move.site v]
    ext
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  rw [s]
  refine ⟨((Set.finite_singleton _).insert _).insert _,?_,f x,f (a.turn x),?_⟩
  · apply (Set.ncard_insert_le x _).trans
    have k := Set.ncard_insert_le (a.turn x) {b.turn x}
    rw [Set.ncard_singleton] at k
    exact Nat.add_le_add_right k 1
  intro y k
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k
  rcases k with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr rfl
  exact .inr r.symm

private theorem no_triple {c d x y z : Y} (u : x = c ∨ x = d)
    (v : y = c ∨ y = d) (w : z = c ∨ z = d) (i : x ≠ y) (j : x ≠ z) (k : y ≠ z) : False := by
  rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w <;>
    first | exact i (u.trans v.symm) | exact j (u.trans w.symm) | exact k (v.trans w.symm)

theorem lost_pair :
    Collision (extent (f := f)) (extent {a,b}) ↔ ¬Touch (joint f) a b := by
  constructor
  · intro l t
    obtain ⟨k,m,c,d,h⟩ := fork_bounds t
    obtain ⟨s,u,g|g⟩ := l.shape
    · obtain ⟨x,y,z,i,j,n,rfl⟩ := g
      exact no_triple (h x (u (.inl rfl))) (h y (u (.inr (.inl rfl))))
        (h z (u (.inr (.inr rfl)))) i j n
    have q := (Set.ncard_le_ncard u k).trans m
    rw [g.size.2] at q
    exact (by decide : ¬4 ≤ 3) q
  intro n
  have k := joint_pair.mp (by_contra fun v => n (.inr v) : {a,b} ∈ joint f)
  have r : a.val ⊆ extent {a,b} := inside (.inl rfl)
  have v : b.val ⊆ extent {a,b} := inside (.inr rfl)
  have g : ¬Elementary f (extent {a,b}) := fun d => n (.inl (Subtype.ext
    ((d.2.2 _ r a.property.1 a.property.2.1).trans
      (d.2.2 _ v b.property.1 b.property.2.1).symm)))
  obtain ⟨s,u,w⟩ := k.contains_shape (a.property.1.mono r) g
  exact (shape_ambiguous w).collision.enlarge u

theorem compatibility (f : X → Y) : alternatives (extent (f := f)) = joint f := by
  ext A
  rw [flag f A]
  constructor
  · intro k a u b v t
    by_contra n
    have g := k {a,b} (Set.pair_subset_iff.mpr ⟨u,v⟩) ⟨a,.inl rfl,b,.inr rfl,n⟩
    exact lost_pair.mp g t
  rintro k B l ⟨a,u,b,v,n⟩
  have g := lost_pair.mpr (show ¬Touch (joint f) a b from fun t => n (k (l u) (l v) t))
  exact g.enlarge (extent_mono (Set.pair_subset_iff.mpr ⟨u,v⟩))

theorem all_or_nothing {A : Set (Move f)} (k : A ∉ joint f) :
    ∃ B ⊆ A, B.Nontrivial ∧ ∀ C : Set (Move f), extent C = extent B → C = B := by
  rw [← compatibility] at k
  by_contra p
  apply k
  intro B l v
  by_contra r
  exact p ⟨B,l,v,fun C e => by_contra fun w => r ⟨C,e,B,rfl,w⟩⟩

/-- In the binary case this test also recovers the full shared-test
geometry, including all larger admissible sets. -/
theorem First.union_replaces (h : First f) :
    Shared.Replaces (alternatives (extent (f := f))) := by
  rw [compatibility]
  exact h.replaces

#print axioms lost_pair
#print axioms compatibility
#print axioms all_or_nothing
#print axioms First.union_replaces

end GaloisForLFunctions.HTGeometry.Distinctions
