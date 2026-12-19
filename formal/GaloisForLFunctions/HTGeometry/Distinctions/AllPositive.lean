import GaloisForLFunctions.HTGeometry.Distinctions.ConstantAnswers

/-!
# When every overlap test suffices for nonnegative populations

For a nonempty family of records this requires a full subcube
of dimension at most two. It suffices to test the shattered
sets as a family and the one- and two-place views as a family.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

theorem two_split {x y : I} (e : x ≠ y) (h : H.Nonempty) (n : ¬together H x y) :
    Splits H {x,y} := by
  refine ⟨{x},⟨fun _ l => Or.inl l,fun g => e (g (Or.inr rfl) : y = x).symm⟩,
    {y},⟨fun _ l => Or.inr l,fun g => e (g (Or.inl rfl))⟩,?_,?_,?_⟩
  · ext i; simp [or_comm]
  · have g : ({x} ∩ {y} : Set I) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun i t => e ((show i = x from t.1).symm.trans t.2)
    rw [g]
    exact within h
  intro D d
  by_cases p : x ∈ D
  · left
    rintro i ⟨l,rfl|rfl⟩
    · rfl
    exact (n ⟨D,d,p,l⟩).elim
  right
  rintro i ⟨l,rfl|rfl⟩
  · exact (p l).elim
  rfl

variable [Fintype I]

theorem small_dimensions (h : H.Nonempty) (k : (⋃₀ H).ncard ≤ 2) : Decomposable H := by
  intro S s
  have m := (Set.ncard_le_ncard s).trans k
  by_cases p : S.ncard = 2
  · obtain ⟨x,y,e,rfl⟩ := Set.ncard_eq_two.mp p
    by_cases b : together H x y
    · obtain ⟨A,a,u,v⟩ := b
      left
      refine ⟨A,a,?_⟩
      rintro i (rfl|rfl)
      · exact u
      exact v
    exact Or.inr (two_split e h b)
  have l : S.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
  left
  by_cases t : S = ∅
  · rw [t]; exact within h
  obtain ⟨i,a⟩ := Set.nonempty_iff_ne_empty.mpr t
  exact sub_observed (single_observed (s a)) (fun _ b => l b a)

def pairViews (C : Set (Set I)) := {A | A ⊆ active C ∧ A.ncard ≤ 2}

omit [Fintype I] in
theorem pair_nonempty (C : Set (Set I)) : (pairViews C).Nonempty :=
  ⟨∅,Set.empty_subset _,by simp⟩

omit [Fintype I] in
theorem pair_complete (C : Set (Set I)) : CompleteIn (pairViews C) (active C) := by
  intro i l j m
  refine ⟨{i,j},⟨?_,?_⟩,Or.inl rfl,Or.inr rfl⟩
  · rintro k (rfl|rfl)
    · exact l
    exact m
  by_cases p : i = j
  · subst j; simp
  rw [Set.ncard_pair p]

variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [Nontrivial R]

theorem positive_all_test (s : C.Nonempty) :
    PositiveGlue C (shattered C) R ∧ PositiveGlue C (pairViews C) R ↔
      active C ∈ shattered C ∧ (active C).ncard ≤ 2 := by
  rw [positive_test s]
  constructor
  · rintro ⟨a,g⟩
    have t := g.lift (fun _ d => downward a d.1)
    obtain ⟨A,b,k⟩ := t.conformal (pair_nonempty C) _ (pair_complete C)
    exact ⟨a,(Set.ncard_le_ncard k).trans b.2⟩
  rintro ⟨a,m⟩
  exact ⟨a,(subcube_glue a (pair_nonempty C)).mpr
    (small_dimensions (trim_nonempty _ (pair_nonempty C)) ((Set.ncard_le_ncard trim_in).trans m))⟩

theorem all_positive :
    (∀ H, PositiveGlue C H R) ↔ C = ∅ ∨ active C ∈ shattered C ∧ (active C).ncard ≤ 2 := by
  constructor
  · intro g
    by_cases e : C = ∅
    · exact Or.inl e
    exact Or.inr ((positive_all_test (R := R) (Set.nonempty_iff_ne_empty.mpr e)).mp ⟨g _,g _⟩)
  intro k H
  by_cases h : H = ∅
  · subst H; exact positive_no_views C
  have n := Set.nonempty_iff_ne_empty.mpr h
  rcases k with rfl|⟨a,m⟩
  · refine positive_largest n.choose_spec fun D d _ => ?_
    obtain ⟨_,e,_⟩ := d ∅
    exact e.elim
  exact (subcube_glue a n).mpr
    (small_dimensions (trim_nonempty _ n) ((Set.ncard_le_ncard trim_in).trans m))

#print axioms two_split
#print axioms small_dimensions
#print axioms pair_complete
#print axioms positive_all_test
#print axioms all_positive

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
