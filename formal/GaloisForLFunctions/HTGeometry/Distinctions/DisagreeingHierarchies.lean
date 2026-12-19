import GaloisForLFunctions.HTGeometry.Distinctions.MovingACut

/-!
# A cut on which two factorizations disagree

Choose a largest missing group in the target and its parent.
Extending the group to a maximal proper block produces a
crossing in one of the hierarchies. Its union must be the
parent, so the chosen group is one side of a binary split.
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

def TopBlock (T : Good I) (P X : Set I) :=
  Node T X ∧ X ⊂ P ∧ ∀ Y, Node T Y → X ⊆ Y → Y ⊂ P → Y ⊆ X

theorem top_above (x : Node T X) (l : X ⊂ P) : ∃ W, TopBlock T P W ∧ X ⊆ W := by
  letI := finite_inputs T
  let S := {Y | Node T Y ∧ X ⊆ Y ∧ Y ⊂ P}
  obtain ⟨W,⟨v,t,r⟩,m⟩ := (Set.toFinite S).exists_maximal ⟨X,x,Set.Subset.rfl,l⟩
  exact ⟨W,⟨v,r,fun _ u a b => m ⟨u,t.trans a,b⟩ a⟩,t⟩

theorem TopBlock.cut (x : TopBlock T P X) (w : Block T W)
    (l : W ⊆ P) (c : Cross X W) : Cut T P X (P \ X) := by
  have s : P ⊆ X ∪ W := by
    by_contra k
    have a : Node T (X ∪ W) :=
      ⟨x.1.1.mono Set.subset_union_left,x.1.2.union w c.2.1⟩
    exact c.not_right (Set.subset_union_right.trans
      (x.2.2 _ a Set.subset_union_left ⟨Set.union_subset x.2.1.1 l,k⟩))
  have e : P \ X = W \ X :=
    Set.ext fun _ => ⟨fun h => ⟨(s h.1).resolve_left h.2,h.2⟩,fun h => ⟨l h.1,h.2⟩⟩
  exact ⟨x.1,by rw [e]; exact ⟨c.2.2,w.diff x.1.2 c.1⟩,Set.disjoint_sdiff_right,
    Set.union_sdiff_cancel x.2.1.1⟩

theorem TopBlock.omitted (x : TopBlock T P X) (h : Full T H) (p : P ∈ H) (v : X ∉ H) :
    Cut T P X (P \ X) := by
  obtain ⟨W,w,m⟩ := h.missing x.1 v
  exact x.cut (h.block w) (m.le x.2.1.1 (h.fits w p)) m

theorem missing_complement (h : Full T H) (g : Full T G) (p : P ∈ H) (q : P ∈ G)
    (a : Child G P A) (n : A ∉ H) : P \ A ∈ G ∧ Cut T P A (P \ A) := by
  obtain ⟨W,w,l⟩ := top_above (g.node a.1) a.2.1
  by_cases m : W ∈ G
  · have e : W = A := Set.Subset.antisymm (a.2.2 W m l w.2.1) l
    exact (w.omitted h p (fun t => n (e ▸ t))).complement g q a
  exact (w.omitted g q m).complement g q a

theorem target_cut (h : Full T H) (g : Full T G) (e : H ≠ G) :
    ∃ P ∈ H ∩ G, ∃ A ∈ G \ H, ∃ B ∈ G, Cut T P A B := by
  letI := finite_inputs T
  have u : (G \ H).Nonempty := Set.sdiff_nonempty.mpr fun l =>
    e (Set.Subset.antisymm (g.maximal h.1 l) l)
  obtain ⟨A,⟨a,n⟩,m⟩ := (Set.toFinite _).exists_maximal u
  have t := (g.node a).1.mono (Set.subset_univ _)
  have k : A ⊂ Set.univ := ⟨Set.subset_univ _,fun l =>
    n ((Set.Subset.antisymm (Set.subset_univ _) l).symm ▸ h.root t)⟩
  obtain ⟨P,q,_,v⟩ := g.parent a (g.root t) k
  have p : P ∈ H := by_contra fun b => v.2.1.2 (m ⟨q,b⟩ v.2.1.1)
  have d := missing_complement h g p q v n
  exact ⟨P,⟨p,q⟩,A,⟨a,n⟩,_,d⟩

theorem Cut.excludes (t : Cut T P A B) (g : Full T G) (a : A ∈ G) (b : B ∈ G)
    (x : X ⊂ P) (m : MeetsBoth X A B) : X ∉ G :=
  fun v => (t.smaller g a b v x).elim (fun l =>
    (m.2.mono (fun _ y => ⟨l y.1,y.2⟩) : (A ∩ B).Nonempty).ne_empty
      (Set.disjoint_iff_inter_eq_empty.mp t.disjoint))
    (fun l => (m.1.mono (fun _ y => ⟨y.2,l y.1⟩) : (A ∩ B).Nonempty).ne_empty
      (Set.disjoint_iff_inter_eq_empty.mp t.disjoint))

#print axioms top_above
#print axioms TopBlock.cut
#print axioms TopBlock.omitted
#print axioms missing_complement
#print axioms target_cut
#print axioms Cut.excludes

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
