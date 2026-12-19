import GaloisForLFunctions.HTGeometry.Distinctions.BinaryNodes

/-!
# The local geometry of a change of grouping

In a full hierarchy, split a node into a group and its sibling,
and split the group again. The three pieces are retained. Any
new group incompatible with exactly the old group must unite
the sibling with one of its two children.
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

theorem Cut.smaller (c : Cut T P A B) (h : Full T H) (a : A ∈ H) (b : B ∈ H)
    (u : W ∈ H) (l : W ⊂ P) : W ⊆ A ∨ W ⊆ B := by
  by_cases e : W ⊆ A
  · exact Or.inl e
  by_cases g : W ⊆ B
  · exact Or.inr g
  have t : A ⊆ W := ((h.fits u a).resolve_left e).resolve_right fun d =>
    g (fun _ m => (c.cover (l.1 m)).resolve_left (Set.disjoint_left.mp d m))
  have v : B ⊆ W := ((h.fits u b).resolve_left g).resolve_right fun d =>
    e (fun _ m => (c.cover (l.1 m)).resolve_right (Set.disjoint_left.mp d m))
  exact (l.2 (c.union.ge.trans (Set.union_subset t v))).elim

theorem Cut.relative (c : Cut T P A B) (h : Full T H) (a : A ∈ H) (b : B ∈ H)
    (p : P ∈ H) (u : W ∈ H) : P ⊆ W ∨ Disjoint P W ∨ W ⊆ A ∨ W ⊆ B := by
  by_cases m : P ⊆ W
  · exact Or.inl m
  rcases (h.fits p u).resolve_left m with v|d
  · exact Or.inr (Or.inr (c.smaller h a b u ⟨v,m⟩))
  exact Or.inr (Or.inl d)

theorem Cut.cross (g : Cut T P X D) (c : Cut T X A B) : Cross X (A ∪ D) := by
  refine ⟨?_,c.left.1.mono (fun _ a => ⟨c.le a,Or.inl a⟩),?_⟩
  · exact c.right.1.mono fun _ b => ⟨c.swap.le b,fun e =>
      e.elim (Set.disjoint_right.mp c.disjoint b) (Set.disjoint_left.mp g.disjoint (c.swap.le b))⟩
  exact g.right.1.mono fun _ d => ⟨Or.inr d,Set.disjoint_right.mp g.disjoint d⟩

theorem Cut.conflict (g : Cut T P X D) (c : Cut T X A B) : Cross (A ∪ D) (B ∪ D) :=
  ⟨c.left.1.mono fun _ a => ⟨Or.inl a,fun e => e.elim (Set.disjoint_left.mp c.disjoint a)
      (Set.disjoint_left.mp g.disjoint (c.le a))⟩,
    g.right.1.mono fun _ d => ⟨Or.inr d,Or.inr d⟩,
    c.right.1.mono fun _ b => ⟨Or.inl b,fun e => e.elim (Set.disjoint_right.mp c.disjoint b)
      (Set.disjoint_left.mp g.disjoint (c.swap.le b))⟩⟩

theorem Cut.replace_fit (g : Cut T P X D) (c : Cut T X A B) (h : Full T H)
    (p : P ∈ H) (x : X ∈ H) (d : D ∈ H) (a : A ∈ H) (b : B ∈ H)
    (w : W ∈ H) (n : W ≠ X) : Fits (A ∪ D) W := by
  have t : A ∪ D ⊆ P := Set.union_subset (c.le.trans g.le) g.swap.le
  rcases g.relative h x d p w with r|s|l|m
  · exact Or.inl (t.trans r)
  · exact Fits.of_disjoint (Set.disjoint_of_subset_left t s)
  · rcases c.smaller h a b w (Set.ssubset_iff_subset_ne.mpr ⟨l,n⟩) with u|u
    · exact Or.inr (Or.inl (u.trans Set.subset_union_left))
    exact Fits.of_disjoint (Set.disjoint_left.mpr fun _ e m => e.elim
      (fun v => Set.disjoint_left.mp c.disjoint v (u m))
      (fun v => Set.disjoint_left.mp g.disjoint (l m) v))
  exact Or.inr (Or.inl (m.trans Set.subset_union_right))

theorem Cut.crossing_choices (g : Cut T P X D) (c : Cut T X A B)
    (m : Cross X W) (p : Fits W P) (d : Fits W D) (a : Fits W A) (b : Fits W B) :
    W = A ∪ D ∨ W = B ∪ D := by
  have e := m.le g.le p
  have u : D ⊆ W := by
    obtain ⟨i,y,z⟩ := m.2.2
    have v := (g.cover (e y)).resolve_left z
    obtain ⟨j,f,k⟩ := m.2.1
    exact (d.chain ⟨i,y,v⟩).resolve_left fun h => Set.disjoint_left.mp g.disjoint f (h k)
  have l : W ⊆ A ∪ B ∪ D := by rw [c.union,g.union]; exact e
  have s {V : Set I} (f : V ⊆ X) (t : Fits W V) : V ⊆ W ∨ Disjoint W V :=
    t.resolve_left fun z => m.not_right (z.trans f)
  rcases s c.le a with r|r <;> rcases s c.swap.le b with t|t
  · exact (m.not_left (c.union.ge.trans (Set.union_subset r t))).elim
  · refine Or.inl (Set.Subset.antisymm ?_ (Set.union_subset r u))
    exact fun _ z => (l z).imp_left fun y => y.resolve_right (Set.disjoint_left.mp t z)
  · refine Or.inr (Set.Subset.antisymm ?_ (Set.union_subset t u))
    exact fun _ z => (l z).imp_left fun y => y.resolve_left (Set.disjoint_left.mp r z)
  obtain ⟨i,v,w⟩ := m.2.1
  exact ((c.cover v).elim (Set.disjoint_left.mp r w) (Set.disjoint_left.mp t w)).elim

#print axioms Cut.smaller
#print axioms Cut.relative
#print axioms Cut.cross
#print axioms Cut.conflict
#print axioms Cut.replace_fit
#print axioms Cut.crossing_choices

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
