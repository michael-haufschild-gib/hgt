import GaloisForLFunctions.HTGeometry.Distinctions.SimultaneousGrouping

/-!
# Cuts of a group of inputs

A cut divides a set into two nonempty admissible blocks.
A block meeting both sides either restricts the cut or allows
one to move the dividing point to its boundary.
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

structure Cut (T : Good I) (P A B : Set I) : Prop where
  left : Node T A
  right : Node T B
  disjoint : Disjoint A B
  union : A ∪ B = P

namespace Cut

theorem swap (t : Cut T P A B) : Cut T P B A :=
  ⟨t.right,t.left,t.disjoint.symm,(Set.union_comm _ _).trans t.union⟩

theorem le (t : Cut T P A B) : A ⊆ P := fun _ a => t.union.le (Or.inl a)

theorem cover (t : Cut T P A B) (p : i ∈ P) : i ∈ A ∨ i ∈ B := t.union.ge p

theorem diff (t : Cut T P A B) : P \ A = B :=
  Set.ext fun _ => ⟨fun m => (t.cover m.1).resolve_left m.2,
    fun m => ⟨t.swap.le m,Set.disjoint_right.mp t.disjoint m⟩⟩

theorem lt (t : Cut T P A B) : A ⊂ P :=
  ⟨t.le,Set.sdiff_nonempty.mp (by rw [t.diff]; exact t.right.1)⟩

theorem meets (t : Cut T P A B) : MeetsBoth P A B :=
  ⟨t.left.1.mono fun _ m => ⟨t.le m,m⟩,t.right.1.mono fun _ m => ⟨t.swap.le m,m⟩⟩

theorem side (t : Cut T P A B) (d : X ⊆ P) (n : ¬ MeetsBoth X A B) :
    X ⊆ A ∨ X ⊆ B := by
  by_cases e : X ⊆ A
  · exact Or.inl e
  obtain ⟨i,x,u⟩ := Set.not_subset.mp e
  exact Or.inr fun j y => (t.cover (d y)).resolve_left fun a =>
    n ⟨⟨j,y,a⟩,⟨i,x,(t.cover (d x)).resolve_left u⟩⟩

theorem restrict (t : Cut T P A B) (x : Block T X) (l : X ⊆ P) (m : MeetsBoth X A B) :
    Cut T X (X ∩ A) (X ∩ B) :=
  ⟨⟨m.1,x.inter t.left.2⟩,⟨m.2,x.inter t.right.2⟩,Set.disjoint_left.mpr fun _ a b =>
     Set.disjoint_left.mp t.disjoint a.2 b.2,Set.ext fun _ =>
    ⟨fun e => e.elim And.left And.left,fun v => (t.cover (l v)).imp
      (fun a => ⟨v,a⟩) (fun a => ⟨v,a⟩)⟩⟩

theorem shift (t : Cut T P A B) (x : Block T X) (l : X ⊆ P) (m : MeetsBoth X A B)
    (s : (A \ X).Nonempty) : Cut T P (A \ X) (B ∪ X) := by
  have z : (X \ A).Nonempty := m.2.mono fun _ a => ⟨a.1,Set.disjoint_right.mp t.disjoint a.2⟩
  have w : (B ∩ X).Nonempty := by rw [Set.inter_comm]; exact m.2
  refine ⟨⟨s,t.left.2.diff x z⟩,⟨t.right.1.mono Set.subset_union_left,t.right.2.union x w⟩,
    Set.disjoint_left.mpr fun _ a b => b.elim (Set.disjoint_left.mp t.disjoint a.1) a.2,?_⟩
  refine Set.Subset.antisymm (Set.union_subset (Set.sdiff_subset.trans t.le)
    (Set.union_subset t.swap.le l)) ?_
  intro i v
  by_cases p : i ∈ X
  · exact Or.inr (Or.inr p)
  exact (t.cover v).imp (fun a => ⟨a,p⟩) Or.inl

theorem nonempty_diff (t : Cut T P A B) (p : X ⊂ P) :
    (A \ X).Nonempty ∨ (B \ X).Nonempty := by
  obtain ⟨i,l,n⟩ := Set.exists_of_ssubset p
  exact (t.cover l).imp (fun g => ⟨i,g,n⟩) (fun g => ⟨i,g,n⟩)

end Cut

/-- An immediate subexpression of a hierarchical factorization. -/
def Child (H : Set (Set I)) (P X : Set I) :=
  X ∈ H ∧ X ⊂ P ∧ ∀ Y ∈ H, X ⊆ Y → Y ⊂ P → Y ⊆ X

theorem Child.below (t : Child H P X) (h : Full T H) (m : Y ∈ H) (s : Y ⊂ P) :
    Y ⊆ X ∨ Disjoint Y X := by
  rcases h.fits m t.1 with a|b|c
  · exact Or.inl a
  · exact Or.inl (t.2.2 _ m b s)
  exact Or.inr c

theorem Full.accept (h : Full T H) (p : P ∈ H) (a : Node T A) (e : A ⊆ P)
    (k : ∀ X ∈ H, X ⊂ P → Fits A X) : A ∈ H := by
  apply h.2 A a
  intro X x
  by_cases s : P ⊆ X
  · exact Or.inl (e.trans s)
  rcases h.fits x p with l|l|d
  · exact k X x ⟨l,s⟩
  · exact (s l).elim
  exact Fits.of_disjoint (Set.disjoint_of_subset_left e d.symm)

#print axioms Cut.diff
#print axioms Cut.side
#print axioms Cut.restrict
#print axioms Cut.shift
#print axioms Child.below
#print axioms Full.accept

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
