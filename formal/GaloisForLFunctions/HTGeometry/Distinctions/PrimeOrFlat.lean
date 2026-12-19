import GaloisForLFunctions.HTGeometry.Distinctions.UnavoidableGroups

/-!
# The two possibilities after unavoidable groups are collapsed

In the absence of a proper nonsingleton strong block, either
no proper nonsingleton block exists or every interaction is the
same. Any two cuts separate a common pair, which forces their
interaction choices to agree.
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

abbrev Edge (T : Good I) (i j : I) := joins (graph T) i j

def Reduced (T : Good I) :=
  ∀ A, Strong T A → A ⊂ Set.univ → A.Subsingleton

def Prime (T : Good I) :=
  ∀ A, Block T A → A ⊂ Set.univ → A.Subsingleton

def Flat (T : Good I) := ∃ e : Prop, ∀ i j, i ≠ j → (Edge T i j ↔ e)

theorem Cut.edge (t : Cut T P A B)
    (a : i ∈ A) (b : j ∈ B) (c : k ∈ A) (d : l ∈ B) : Edge T i j ↔ Edge T k l :=
  ((view_iff _ _ _ _ _ _).mp (t.left.2.rectangle t.right.2 t.disjoint a b c d)).2

theorem Cut.compare_left (s : Cut T Set.univ A B) (t : Cut T Set.univ C D)
    (a : i ∈ A) (b : j ∈ B) (c : k ∈ C) (d : l ∈ D) (p : k ∈ A) (q : l ∈ A) :
    Edge T i j ↔ Edge T k l := by
  rcases t.cover (Set.mem_univ j) with u|u
  · exact (s.edge a b q b).trans (joins_symm.trans (t.edge u d c d))
  exact (s.edge a b p b).trans (t.edge c u c d)

theorem Cut.compare (s : Cut T Set.univ A B) (t : Cut T Set.univ C D)
    (a : i ∈ A) (b : j ∈ B) (c : k ∈ C) (d : l ∈ D) : Edge T i j ↔ Edge T k l := by
  rcases s.cover (Set.mem_univ k) with p|p <;> rcases s.cover (Set.mem_univ l) with q|q
  · exact s.compare_left t a b c d p q
  · exact s.edge a b p q
  · exact (s.edge a b q p).trans joins_symm
  exact joins_symm.trans (s.swap.compare_left t b a c d p q)

theorem Reduced.no_cut (r : Reduced T)
    (n : ¬ ∃ A B, Cut T Set.univ A B) : Prime T := by
  intro A a l
  by_cases z : A.Nonempty
  · obtain ⟨X,x,m⟩ := top_above (show Node T A from ⟨z,a⟩) l
    have k : Strong T X := ⟨x.1,fun B b => by_contra fun t =>
      n ⟨_,_,x.cut b (Set.subset_univ _) (cross_iff.mpr t)⟩⟩
    exact fun _ p _ q => r X k x.2.1 (m p) (m q)
  exact fun _ p => (z ⟨_,p⟩).elim

theorem Reduced.of_cut (r : Reduced T) (s : Cut T Set.univ A B) : Flat T := by
  obtain ⟨i,a⟩ := s.left.1
  obtain ⟨j,b⟩ := s.right.1
  refine ⟨Edge T i j,fun k l n => ?_⟩
  have m := r _ (inseparable_strong T k) (proper_inseparable s k)
  obtain ⟨_,_,t,c,d⟩ := apart_cut (show l ∉ inseparable T k from fun v =>
    n (m (inseparable_self _ _) v))
  exact t.compare s c d a b

theorem Reduced.dichotomy (r : Reduced T) : Prime T ∨ Flat T := by
  by_cases s : ∃ A B, Cut T Set.univ A B
  · obtain ⟨_,_,p⟩ := s
    exact Or.inr (r.of_cut p)
  exact Or.inl (r.no_cut s)

def Interval (T : Good I) (A : Set I) :=
  ∀ i ∈ A, ∀ k ∈ A, ∀ j, precedes T i j → precedes T j k → j ∈ A

theorem Flat.blocks (h : Flat T) : Block T A ↔ Interval T A := by
  refine ⟨fun v _ a _ b _ p q => v.convex a b p q,fun t i a j b k n => ?_⟩
  have u : i ≠ k := fun e => n (e ▸ a)
  have v : j ≠ k := fun e => n (e ▸ b)
  obtain ⟨e,s⟩ := h
  apply (view_iff _ _ _ _ _ _).mpr
  refine ⟨⟨fun p => ?_,fun q => ?_⟩,(s _ _ u).trans (s _ _ v).symm⟩
  · exact (precedes_iff_not T v).mpr fun m => n (t _ a _ b _ p m)
  exact (precedes_iff_not T u).mpr fun m => n (t _ b _ a _ q m)

#print axioms Cut.compare
#print axioms Reduced.no_cut
#print axioms Reduced.of_cut
#print axioms Reduced.dichotomy
#print axioms Flat.blocks

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
