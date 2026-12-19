import GaloisForLFunctions.HTGeometry.Distinctions.Families.SingleProfile

/-!
# Testing a marked 00 row by containment

If the opposite classes together outnumber every column frequency,
some opposite row avoids each given coordinate. Uniting it with a
marked 00 row gives a containment test in a trimmed opposite class.
These tests separate all the marked 00 rows.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary

variable {I : Type*} [Finite I] {C : Set (Set I)} {P R S T : Set I} {x y z : I} {k : ℕ}

private theorem opposite_misses (h : frequency C z <
    (opposite C x y).ncard + (opposite C y x).ncard) :
    ∃ U ∈ opposite C x y ∪ opposite C y x, z ∉ U := by
  by_contra n
  have u : opposite C x y ∪ opposite C y x ⊆ affirmative C z :=
    fun U v => ⟨v.elim (fun r => r.1.1) (fun r => r.1.1),by_contra fun w => n ⟨U,v,w⟩⟩
  have d : Disjoint (opposite C x y) (opposite C y x) :=
    Set.disjoint_left.mpr fun _ s t => s.1.2 t.2
  exact h.not_ge ((Set.ncard_union_eq d).symm.le.trans (Set.ncard_le_ncard u))

omit [Finite I] in
private theorem test_from_union (u : UnionClosed C) (s : S ∈ bothNo C x y) (b : z ∈ S)
    (t : T ∈ bothNo C x y) (w : z ∉ T) (n : ¬ T ⊆ P)
    {U : Set I} (a : U ∈ opposite C x y) (r : z ∉ U) :
    T ∪ U ∈ marks (trimmed C x y) P := by
  have v : T ∪ U ∈ opposite C x y :=
    ⟨⟨u _ t.1.1 _ a.1.1,fun m => m.elim t.1.2 a.1.2⟩,Or.inr a.2⟩
  have h : T ∪ U ≠ lastNo C x := by
    intro e
    have g : z ∈ T ∪ U := e.ge ((on_zero s).1 b)
    exact g.elim w r
  exact ⟨⟨v,h⟩,fun f => n (Set.subset_union_left.trans f)⟩

private theorem recovered_test (u : UnionClosed C) (l : ∀ S ∈ C, S ⊆ R)
    (h : ∀ z ∈ R, frequency C z < (opposite C x y).ncard + (opposite C y x).ncard)
    (s : S ∈ bothNo C x y) (t : T ∈ marks (bothNo C x y) P)
    (f : containing (marks (trimmed C x y) P ∪ marks (trimmed C y x) P) T ⊆
      containing (marks (trimmed C x y) P ∪ marks (trimmed C y x) P) S) : S ⊆ T := by
  intro z b
  by_contra w
  obtain ⟨U,a,r⟩ := opposite_misses (h z (l _ s.1.1 b))
  have g : T ∪ U ∈ marks (trimmed C x y) P ∪ marks (trimmed C y x) P := by
    rcases a with a|a
    · exact Or.inl (test_from_union u s b t.1 w t.2 a r)
    have i := t.1
    rw [bothNo_symm] at s i
    exact Or.inr (test_from_union u s b i w t.2 a r)
  have d : z ∈ T ∪ U := (f ⟨g,Set.subset_union_left⟩).2 b
  exact d.elim w r

theorem mark_capacity (u : UnionClosed C) (l : ∀ S ∈ C, S ⊆ R)
    (h : ∀ z ∈ R, frequency C z < (opposite C x y).ncard + (opposite C y x).ncard)
    (P : Set I) :
    (marks (bothNo C x y) P).ncard ≤
      2 ^ (marks (trimmed C x y) P ∪ marks (trimmed C y x) P).ncard := by
  let W := marks (trimmed C x y) P ∪ marks (trimmed C y x) P
  change (marks (bothNo C x y) P).ncard ≤ 2 ^ W.ncard
  rw [← Set.ncard_powerset W]
  refine Set.ncard_le_ncard_of_injOn (containing W) (fun _ _ => Set.mem_powerset
    (fun _ t => t.1)) ?_
  intro S s T t b
  exact Set.Subset.antisymm (recovered_test u l h s.1 t b.ge)
    (recovered_test u l h t.1 s b.le)

/-- When the 11 rows consist entirely of maximal negatives and the top,
and the two trimmed classes have the same size, the 00 class is
strictly smaller than those trimmed classes once it has four rows. -/
theorem strict_rectangle_bound (u : UnionClosed C) (e : ∅ ∈ C) (r : R ∈ C)
    (l : ∀ S ∈ C, S ⊆ R) (v : x ∈ R) (w : y ∈ R)
    (p : lastNo C x ∈ minimalProfiles C R) (q : lastNo C y ∈ minimalProfiles C R)
    (j : lastNo C x ≠ lastNo C y)
    (m : ∀ z ∈ R, frequency C z ≤ (profiles C R).ncard + k)
    (h : ∀ z ∈ R, frequency C z < (opposite C x y).ncard + (opposite C y x).ncard)
    (g : bothYes C x y ⊆ insert R (profiles C R)) (f : 0 < k)
    (b : (trimmed C x y).ncard = k) (d : (trimmed C y x).ncard = k)
    (a : 4 ≤ (bothNo C x y).ncard) : (bothNo C x y).ncard < k := by
  by_contra n
  obtain ⟨P,_,t,s⟩ := single_profile u e l v w g f (le_of_not_gt n) (by omega)
    b d (fun _ i => profile_budget u e r m v w p q j i)
  have β := (mark_capacity u l h P).trans (Nat.pow_le_pow_right (by decide) s)
  have c : bothNo C x y \ {∅} ⊆ marks (bothNo C x y) P := fun S y =>
    ⟨y.1,t S y.1 (Set.nonempty_iff_ne_empty.mpr y.2)⟩
  have γ := Set.ncard_le_ncard c
  rw [Set.ncard_sdiff_singleton_of_mem
    (show ∅ ∈ bothNo C x y from ⟨⟨e,Set.notMem_empty _⟩,Set.notMem_empty _⟩)] at γ
  omega

#print axioms mark_capacity
#print axioms strict_rectangle_bound

end GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary
