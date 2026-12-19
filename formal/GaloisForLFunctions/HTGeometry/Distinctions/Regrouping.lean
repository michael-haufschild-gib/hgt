import GaloisForLFunctions.HTGeometry.Distinctions.ThreePieces

/-!
# Reversible elementary exchanges

Two complete hierarchies differ by one exchange if one node
from each can be deleted to leave the same hierarchy. The
replaced nodes must overlap. An admissible new association of
three pieces produces precisely such a move.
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

def rotate (H : Set (Set I)) (X Y : Set I) := insert Y (H \ {X})

def Turn (T : Good I) (H G : Set (Set I)) :=
  Full T H ∧ Full T G ∧ ∃ X ∈ H, ∃ Y ∈ G, X ≠ Y ∧ H \ {X} = G \ {Y}

theorem Turn.symm (t : Turn T H G) : Turn T G H := by
  obtain ⟨h,g,X,x,Y,y,n,r⟩ := t
  exact ⟨g,h,Y,y,X,x,n.symm,r.symm⟩

theorem exchange_cross (h : Full T H) (g : Full T G) (_x : X ∈ H) (y : Y ∈ G)
    (n : X ≠ Y) (r : H \ {X} = G \ {Y}) : Cross X Y := by
  have z : Y ∉ H := fun b => (r.le (show Y ∈ H \ {X} from ⟨b,n.symm⟩)).2 rfl
  obtain ⟨W,w,c⟩ := h.missing (g.node y) z
  by_cases e : W = X
  · exact e ▸ c.symm
  exact (cross_iff.mp c (g.fits y (r.le ⟨w,e⟩).1)).elim

theorem exchanged (h : Full T H) (x : X ∈ H) (s : Cross X Y) (g : Full T (rotate H X Y)) :
    Turn T H (rotate H X Y) := by
  have n : X ≠ Y := fun e => s.not_left e.le
  have z : Y ∉ H := fun b => cross_iff.mp s (h.fits x b)
  refine ⟨h,g,X,x,Y,Or.inl rfl,n,Set.Subset.antisymm ?_ ?_⟩
  · exact fun _ m => ⟨Or.inr m,fun e => z ((show _ = Y from e) ▸ m.1)⟩
  exact fun _ m => m.1.resolve_left m.2

theorem Hierarchy.sub (h : Hierarchy T H) (l : K ⊆ H) : Hierarchy T K :=
  ⟨fun _ k => h.1 _ (l k),fun _ a _ b => h.2 _ (l a) _ (l b)⟩

theorem Cut.turn (g : Cut T P X D) (c : Cut T X A B) (h : Full T H) (p : P ∈ H)
    (x : X ∈ H) (d : D ∈ H) (a : A ∈ H) (b : B ∈ H) (u : Block T (A ∪ D)) :
    Turn T H (rotate H X (A ∪ D)) := by
  apply exchanged h x (g.cross c)
  have v : Node T (A ∪ D) := ⟨c.left.1.mono Set.subset_union_left,u⟩
  refine ⟨(h.1.sub Set.sdiff_subset).add v (fun _ m =>
    g.replace_fit c h p x d a b m.1 m.2),?_⟩
  intro W w t
  have k : Fits W (A ∪ D) := t _ (Or.inl rfl)
  have q : ∀ V ∈ H, V ≠ X → Fits W V := fun _ z n => t _ (Or.inr ⟨z,n⟩)
  by_cases m : Fits W X
  · have n : W ≠ X := fun e => cross_iff.mp (g.cross c) (e ▸ k)
    exact Or.inr ⟨h.2 _ w fun V z => by
      by_cases e : V = X
      · exact e.symm ▸ m
      exact q _ z e,n⟩
  have r := (cross_iff.mpr m).symm
  have no : D ≠ X := by
    obtain ⟨i,m⟩ := g.right.1
    exact fun e => Set.disjoint_left.mp g.disjoint (e.le m) m
  rcases g.crossing_choices c r (q _ p (fun e => g.lt.2 e.le)) (q _ d no)
      (q _ a (fun e => c.lt.2 e.ge)) (q _ b (fun e => c.swap.lt.2 e.ge)) with l|l
  · exact Or.inl l
  rw [l] at k
  exact (cross_iff.mp (g.conflict c) k.symm).elim

#print axioms Turn.symm
#print axioms exchange_cross
#print axioms exchanged
#print axioms Cut.turn

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
