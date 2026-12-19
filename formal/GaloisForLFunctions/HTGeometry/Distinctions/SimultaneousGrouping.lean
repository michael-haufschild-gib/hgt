import GaloisForLFunctions.HTGeometry.Distinctions.BlockHierarchies

/-!
# Recovering compatibility from simultaneous factorization

Ask whether proposed groups of inputs can all occur at some
stages of a successive coarsening through which the operation
actually factors. This forces precisely the hierarchy condition.
One canonical realization groups by increasing cardinality.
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

def Level (T : Good I) (r : Setoid I) :=
  ∃! z : Good (Quotient r) × Local (Quotient.mk r), substitute z.1 z.2 = T

def groupAt (r : Setoid I) (i : I) := {j | r j i}

theorem level_iff (r : Setoid I) :
    Level T r ↔ ∀ i, Block T (groupAt r i) := by
  have s : Function.Surjective (Quotient.mk r) := Quotient.mk_surjective
  have k (i : I) : groupAt r i = {j | Quotient.mk r j = Quotient.mk r i} :=
    Set.ext fun _ => ⟨Quotient.sound,Quotient.exact⟩
  rw [Level,← factor_iff s]
  constructor
  · intro g i; rw [k]; exact g _
  intro h a
  obtain ⟨i,rfl⟩ := s a
  rw [← k]
  exact h i

def Together (T : Good I) (H : Set (Set I)) :=
  ∃ r : ℕ → Setoid I, Monotone r ∧ (∀ n, Level T (r n)) ∧
    ∀ A ∈ H, ∃ n i, A = groupAt (r n) i

theorem levels_fit {r s : Setoid I} (v : r ≤ s) (i j : I) :
    Fits (groupAt r i) (groupAt s j) := by
  by_cases e : s i j
  · exact Or.inl fun _ l => s.trans (v l) e
  exact Fits.of_disjoint (Set.disjoint_left.mpr fun _ a b => e (s.trans (s.symm (v a)) b))

theorem Together.hierarchy (h : Together T H) : Hierarchy T H := by
  obtain ⟨r,m,l,t⟩ := h
  constructor
  · intro A a
    obtain ⟨n,i,rfl⟩ := t A a
    exact ⟨⟨i,(r n).refl _⟩,(level_iff _).mp (l n) i⟩
  intro A a B b
  obtain ⟨n,i,rfl⟩ := t _ a
  obtain ⟨k,j,rfl⟩ := t _ b
  rcases le_total n k with e|e
  · exact levels_fit (m e) _ _
  exact (levels_fit (m e) _ _).symm

namespace Hierarchy

def filterAt (h : Hierarchy T H) (n : ℕ) : Setoid I where
  r i j := i = j ∨ ∃ A ∈ H, A.ncard ≤ n ∧ i ∈ A ∧ j ∈ A
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro i j (rfl|⟨A,a,l,x,y⟩)
      · exact Or.inl rfl
      exact Or.inr ⟨A,a,l,y,x⟩
    rintro i j k (rfl|⟨A,a,l,x,y⟩) t
    · exact t
    rcases t with rfl|⟨B,b,d,v,w⟩
    · exact Or.inr ⟨A,a,l,x,y⟩
    rcases (h.2 _ a _ b).chain ⟨_,y,v⟩ with u|u
    · exact Or.inr ⟨B,b,d,u x,w⟩
    exact Or.inr ⟨A,a,l,x,u w⟩

theorem filter_mono (h : Hierarchy T H) : Monotone h.filterAt := by
  intro n k p x y e
  rcases e with t|⟨A,a,l,u,v⟩
  · exact Or.inl t
  exact Or.inr ⟨A,a,l.trans p,u,v⟩

theorem filter_level (h : Hierarchy T H) (n : ℕ) : Level T (h.filterAt n) := by
  letI := finite_inputs T
  apply (level_iff _).mpr
  intro i
  let C := {A ∈ H | A.ncard ≤ n ∧ i ∈ A}
  by_cases e : C.Nonempty
  · obtain ⟨B,⟨b,l,x⟩,q⟩ := (Set.toFinite C).exists_maximal e
    have k : groupAt (h.filterAt n) i = B := by
      apply Set.Subset.antisymm
      · rintro j (rfl|⟨A,a,d,y,z⟩)
        · exact x
        rcases (h.2 _ a _ b).chain ⟨_,z,x⟩ with u|u
        · exact u y
        exact q ⟨a,d,z⟩ u y
      exact fun _ v => Or.inr ⟨B,b,l,v,x⟩
    rw [k]; exact (h.1 _ b).2
  have k : groupAt (h.filterAt n) i = {i} := by
    ext j
    exact ⟨fun t => t.resolve_right fun ⟨A,a,d,_,u⟩ => e ⟨A,a,d,u⟩,Or.inl⟩
  rw [k]; exact Block.single _ _

theorem attained (h : Hierarchy T H) (a : A ∈ H) (x : i ∈ A) :
    A = groupAt (h.filterAt A.ncard) i := by
  letI := finite_inputs T
  refine Set.Subset.antisymm (fun _ m => Or.inr ⟨A,a,le_rfl,m,x⟩) ?_
  rintro j (rfl|⟨B,b,l,y,z⟩)
  · exact x
  rcases (h.2 _ b _ a).chain ⟨_,z,x⟩ with u|u
  · exact u y
  exact (Set.eq_of_subset_of_ncard_le u l).ge y

theorem together (h : Hierarchy T H) : Together T H :=
  ⟨h.filterAt,h.filter_mono,h.filter_level,fun _ a => by
    obtain ⟨i,x⟩ := (h.1 _ a).1
    exact ⟨_,i,h.attained a x⟩⟩

end Hierarchy

theorem simultaneous : Together T H ↔ Hierarchy T H :=
  ⟨Together.hierarchy,Hierarchy.together⟩

#print axioms level_iff
#print axioms Together.hierarchy
#print axioms Hierarchy.filter_mono
#print axioms Hierarchy.filter_level
#print axioms Hierarchy.attained
#print axioms simultaneous

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
