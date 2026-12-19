import GaloisForLFunctions.HTGeometry.Distinctions.CutsOfGroups

/-!
# A cut forces two immediate subexpressions

If any cut of a node exists, every maximal hierarchy containing
the node divides it into exactly two children. The cut itself need
not be displayed. The obstruction to displaying it has a unique
child meeting both sides.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I : Type u} {T : Good I} {A B C D E W X Y Z P Q : Set I}
  {i j k l : I} {H G K : Set (Set I)}

theorem Full.find_child (_h : Full T H) (s : X ⊂ P) (m : X ∈ H) :
    ∃ Y, Child H P Y ∧ X ⊆ Y := by
  letI := finite_inputs T
  let S := {Y ∈ H | X ⊆ Y ∧ Y ⊂ P}
  obtain ⟨Y,⟨u,l,b⟩,e⟩ := (Set.toFinite S).exists_maximal ⟨X,m,Set.Subset.rfl,s⟩
  exact ⟨Y,⟨u,b,fun _ a k v => e ⟨a,l.trans k,v⟩ k⟩,l⟩

theorem Full.parent (_h : Full T H) (m : X ∈ H) (p : P ∈ H) (s : X ⊂ P) :
    ∃ Y ∈ H, Y ⊆ P ∧ Child H Y X := by
  letI := finite_inputs T
  let S := {Y ∈ H | X ⊂ Y ∧ Y ⊆ P}
  obtain ⟨Y,⟨u,l,b⟩,e⟩ := (Set.toFinite S).exists_minimal ⟨P,p,s,Set.Subset.rfl⟩
  refine ⟨Y,u,b,m,l,fun Z z a g => ?_⟩
  exact by_contra fun n => g.2 (e ⟨z,⟨a,n⟩,g.1.trans b⟩ g.1)

theorem Cut.included (t : Cut T P A B) (h : Full T H) (p : P ∈ H)
    (s : ∀ X ∈ H, X ⊂ P → X ⊆ A ∨ X ⊆ B) : A ∈ H ∧ B ∈ H := by
  constructor
  · exact h.accept p t.left t.le fun X x k => (s X x k).elim (fun l => Or.inr (Or.inl l))
      (fun r => Fits.of_disjoint (Set.disjoint_of_subset_left r t.disjoint.symm).symm)
  exact h.accept p t.right t.swap.le fun X x k => (s X x k).elim
    (fun r => Fits.of_disjoint (Set.disjoint_of_subset_left r t.disjoint).symm)
    (fun l => Or.inr (Or.inl l))

theorem Cut.across_child (t : Cut T P A B) (h : Full T H) (p : P ∈ H)
    (x : Child H P X) (m : MeetsBoth X A B) (s : (A \ X).Nonempty) :
    A \ X ∈ H ∧ B ∪ X ∈ H := by
  apply (t.shift (h.block x.1) x.2.1.1 m s).included h p
  intro Y y l
  rcases x.below h y l with k|k
  · exact Or.inr (k.trans Set.subset_union_right)
  have n : ¬ MeetsBoth Y A B :=
    no_grid t.left.2 t.right.2 t.disjoint (h.block x.1) (h.block y) k.symm m
  rcases t.side l.1 n with a|b
  · exact Or.inl (Set.subset_sdiff.mpr ⟨a,k⟩)
  exact Or.inr (b.trans Set.subset_union_left)

theorem Cut.display (t : Cut T P A B) (h : Full T H) (p : P ∈ H) :
    ∃ C ∈ H, ∃ D ∈ H, Cut T P C D := by
  by_cases a : ∃ X ∈ H, X ⊂ P ∧ MeetsBoth X A B
  · obtain ⟨X,x,s,m⟩ := a
    obtain ⟨Y,u,l⟩ := h.find_child s x
    rcases t.nonempty_diff u.2.1 with b|b
    · have q := t.across_child h p u (m.up l) b
      exact ⟨_,q.1,_,q.2,t.shift (h.block u.1) u.2.1.1 (m.up l) b⟩
    have q := t.swap.across_child h p u (m.symm.up l) b
    exact ⟨_,q.1,_,q.2,t.swap.shift (h.block u.1) u.2.1.1 (m.symm.up l) b⟩
  have u := t.included h p fun _ x l => t.side l.1 fun m => a ⟨_,x,l,m⟩
  exact ⟨_,u.1,_,u.2,t⟩

theorem Cut.children (t : Cut T P A B) (h : Full T H) (a : A ∈ H) (b : B ∈ H)
    (x : Child H P X) : X = A ∨ X = B := by
  rcases x.below h a t.lt with l|d
  · rcases x.below h b t.swap.lt with k|m
    · exact (x.2.1.2 (t.union.ge.trans (Set.union_subset l k))).elim
    exact Or.inl (Set.Subset.antisymm (fun _ z =>
      (t.cover (x.2.1.1 z)).resolve_right (Set.disjoint_right.mp m z)) l)
  have r : X ⊆ B := fun _ z => (t.cover (x.2.1.1 z)).resolve_left (Set.disjoint_right.mp d z)
  exact Or.inr (Set.Subset.antisymm r (x.2.2 B b r t.swap.lt))

theorem Cut.complement (t : Cut T P A B) (h : Full T H) (p : P ∈ H)
    (x : Child H P X) : P \ X ∈ H ∧ Cut T P X (P \ X) := by
  obtain ⟨C,c,D,d,r⟩ := t.display h p
  rcases r.children h c d x with e|e
  · rw [e,r.diff]; exact ⟨d,r⟩
  rw [e,r.swap.diff]; exact ⟨c,r.swap⟩

#print axioms Full.find_child
#print axioms Full.parent
#print axioms Cut.included
#print axioms Cut.across_child
#print axioms Cut.display
#print axioms Cut.children
#print axioms Cut.complement

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
