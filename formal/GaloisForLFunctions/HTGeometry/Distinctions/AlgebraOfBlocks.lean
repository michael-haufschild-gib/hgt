import GaloisForLFunctions.HTGeometry.Distinctions.FactorizationOfLaws

/-!
# The algebra of admissible groups

Blocks intersect and can be united on contact. Overlapping
blocks also admit both differences. On the three resulting
regions all ordered comparisons in the direction from one
exclusive part to the other coincide.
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

theorem finite_inputs (T : Good I) : Finite I := (all_inputs T).finite

theorem Block.empty (T : Good I) : Block T ∅ := fun _ p => p.elim

theorem Block.whole (T : Good I) : Block T Set.univ :=
  fun _ _ _ _ k n => (n (Set.mem_univ k)).elim

theorem Block.single (T : Good I) (i : I) : Block T {i} := by
  rintro _ rfl _ rfl _ _
  rfl

theorem Block.inter (h : Block T A) (g : Block T B) : Block T (A ∩ B) := by
  intro i a j b k n
  by_cases p : k ∈ A
  · exact g i a.2 j b.2 _ fun t => n ⟨p,t⟩
  exact h i a.1 j b.1 _ p

theorem Block.union (h : Block T A) (g : Block T B) (m : (A ∩ B).Nonempty) :
    Block T (A ∪ B) := by
  obtain ⟨y,u,v⟩ := m
  intro i a j b k n
  have l (i : I) (a : i ∈ A ∪ B) : view T i k = view T y k :=
    a.elim (fun p => h _ p _ u _ fun t => n (Or.inl t))
      (fun p => g _ p _ v _ fun t => n (Or.inr t))
  exact (l _ a).trans (l _ b).symm

theorem Block.diff (h : Block T A) (g : Block T B) (m : (B \ A).Nonempty) :
    Block T (A \ B) := by
  obtain ⟨x,u,v⟩ := m
  intro i a j b k n
  by_cases r : k ∈ A
  · have t : k ∈ B := by_contra fun p => n ⟨r,p⟩
    exact (g.other t u a.2).trans ((h _ a.1 _ b.1 _ v).trans (g.other u t b.2))
  exact h i a.1 j b.1 k r

theorem Block.rectangle (h : Block T A) (g : Block T B) (d : Disjoint A B)
    (a : i ∈ A) (b : j ∈ B) (c : k ∈ A) (e : l ∈ B) : view T i j = view T k l :=
  (h _ a _ c _ (Set.disjoint_right.mp d b)).trans (g.other b e (Set.disjoint_left.mp d c))

theorem Block.convex (h : Block T A) (a : i ∈ A) (b : k ∈ A)
    (p : precedes T i j) (q : precedes T j k) : j ∈ A := by
  by_contra n
  have t := ((view_iff _ _ _ _ _ _).mp (h _ a _ b _ n)).1.mp p
  exact precedes_asymm t q

def MeetsBoth (X A B : Set I) := (X ∩ A).Nonempty ∧ (X ∩ B).Nonempty

theorem MeetsBoth.symm (h : MeetsBoth X A B) : MeetsBoth X B A := ⟨h.2,h.1⟩

theorem MeetsBoth.up (h : MeetsBoth X A B) (l : X ⊆ Y) : MeetsBoth Y A B :=
  ⟨h.1.mono fun _ m => ⟨l m.1,m.2⟩,h.2.mono fun _ m => ⟨l m.1,m.2⟩⟩

theorem no_grid (a : Block T A) (b : Block T B) (d : Disjoint A B)
    (x : Block T X) (y : Block T Y) (s : Disjoint X Y)
    (p : MeetsBoth X A B) (q : MeetsBoth Y A B) : False := by
  obtain ⟨⟨i,u,v⟩,⟨j,h,g⟩⟩ := p
  obtain ⟨⟨k,t,w⟩,⟨l,r,z⟩⟩ := q
  have e := (x.rectangle y s u r h t).trans (b.rectangle a d.symm g w z v)
  have n : i ≠ l := fun p => Set.disjoint_left.mp d v (p.symm ▸ z)
  have k := ((view_iff _ _ _ _ _ _).mp e).1
  rcases precedes_total ((all_inputs T).2 i) n with s|s
  · exact precedes_asymm s (k.mp s)
  exact precedes_asymm s (k.mpr s)

theorem common_comparisons (a : Block T A) (b : Block T B)
    (x : i ∈ A \ B) (y : j ∈ A ∩ B) (z : k ∈ B \ A) :
    view T i j = view T i k ∧ view T i k = view T j k :=
  ⟨b.other y.2 z.1 x.2,a _ x.1 _ y.1 _ z.2⟩

#print axioms Block.inter
#print axioms Block.union
#print axioms Block.diff
#print axioms Block.rectangle
#print axioms Block.convex
#print axioms no_grid
#print axioms common_comparisons

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
