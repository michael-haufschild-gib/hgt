import GaloisForLFunctions.HTGeometry.Distinctions.ConnectedFactorizations

/-!
# An elementary exchange has a unique reverse choice

Deleting one node of a complete factorization leaves either
one completion or exactly two. The linear priority order
prevents a third association of the three pieces.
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

def Alternative (T : Good I) (H : Set (Set I)) (X Y : Set I) :=
  Block T Y ∧ Cross X Y ∧ ∀ W ∈ H, W ≠ X → Fits Y W

theorem Cut.no_third (g : Cut T P X D) (c : Cut T X A B)
    (t : Block T (A ∪ D)) : ¬ Block T (B ∪ D) := by
  intro u
  obtain ⟨i,a⟩ := c.left.1
  obtain ⟨j,b⟩ := c.right.1
  obtain ⟨k,d⟩ := g.right.1
  have r : i ∉ B ∪ D := fun e => e.elim (Set.disjoint_left.mp c.disjoint a)
    (Set.disjoint_left.mp g.disjoint (c.le a))
  have s : j ∉ A ∪ D := fun e => e.elim (Set.disjoint_right.mp c.disjoint b)
    (Set.disjoint_left.mp g.disjoint (c.swap.le b))
  have eq := (u.other (Or.inl b) (Or.inr d) r).trans
    ((g.left.2 _ (c.le a) _ (c.swap.le b) _ (Set.disjoint_right.mp g.disjoint d)).trans
      (t.other (Or.inr d) (Or.inl a) s))
  have l := ((view_iff _ _ _ _ _ _).mp eq).1
  have n : i ≠ j := fun e => r (Or.inl (e.symm ▸ b))
  rcases precedes_total ((all_inputs T).2 i) n with p|p
  · exact precedes_asymm p (l.mp p)
  exact precedes_asymm p (l.mpr p)

namespace Alternative

theorem cuts (u : Alternative T H X Y) (h : Full T H) (x : X ∈ H) :
    Cut T (X ∪ Y) X (Y \ X) ∧ Cut T X (X ∩ Y) (X \ Y) ∧ Y = X ∩ Y ∪ Y \ X := by
  obtain ⟨a,b,d,_⟩ := corners h x u.1 u.2.1 u.2.2
  refine ⟨⟨h.node x,h.node d,Set.disjoint_sdiff_right,?_⟩,
    ⟨h.node a,h.node b,Set.disjoint_left.mpr fun _ l t => t.2 l.2,Set.inter_union_sdiff _ _⟩,?_⟩
  · ext i
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  rw [Set.inter_comm,Set.inter_union_sdiff]

theorem gives_turn (u : Alternative T H X Y) (h : Full T H) (x : X ∈ H) :
    Turn T H (rotate H X Y) := by
  obtain ⟨g,c,y⟩ := u.cuts h x
  obtain ⟨a,b,d,p⟩ := corners h x u.1 u.2.1 u.2.2
  have k := g.turn c h p x d a b (show Block T (X ∩ Y ∪ Y \ X) from by rw [← y]; exact u.1)
  rw [← y] at k
  exact k

theorem unique (u : Alternative T H X Y) (v : Alternative T H X Z)
    (h : Full T H) (x : X ∈ H) : Z = Y := by
  obtain ⟨g,c,y⟩ := u.cuts h x
  obtain ⟨a,b,d,p⟩ := corners h x u.1 u.2.1 u.2.2
  have n : Y \ X ≠ X := by
    obtain ⟨i,m⟩ := g.right.1
    exact fun e => Set.disjoint_left.mp g.disjoint (e.le m) m
  rcases g.crossing_choices c v.2.1 (v.2.2 _ p fun e => g.lt.2 e.le) (v.2.2 _ d n)
    (v.2.2 _ a fun e => c.lt.2 e.ge) (v.2.2 _ b fun e => c.swap.lt.2 e.ge) with l|l
  · exact l.trans y.symm
  exact (g.no_third c (show Block T (X ∩ Y ∪ Y \ X) from by rw [← y]; exact u.1) (l ▸ v.1)).elim

end Alternative

theorem alternative_iff (h : Full T H) (x : X ∈ H) :
    Alternative T H X Y ↔ Y ∉ H ∧ Full T (rotate H X Y) := by
  constructor
  · exact fun u => ⟨fun y => cross_iff.mp u.2.1 (h.fits x y),(u.gives_turn h x).2.1⟩
  rintro ⟨n,g⟩
  have y : Y ∈ rotate H X Y := Or.inl rfl
  have k : ∀ W ∈ H, W ≠ X → Fits Y W := fun _ w e => g.fits y (Or.inr ⟨w,e⟩)
  refine ⟨g.block y,cross_iff.mpr fun f => n (h.2 _ (g.node y) ?_),k⟩
  intro W w
  by_cases l : W = X
  · exact l.symm ▸ f.symm
  exact k W w l

#print axioms Cut.no_third
#print axioms Alternative.cuts
#print axioms Alternative.gives_turn
#print axioms Alternative.unique
#print axioms alternative_iff

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
