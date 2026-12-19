import GaloisForLFunctions.HTGeometry.Distinctions.Families.DominantProfiles

/-!
# Profile rectangles at the lower count

For a minimal profile P, all other profiles and the top already mark P.
Only the remaining votes are available to the three smaller cells. If
the 11 cell contains only profiles and the top, the opposite rectangles
for distinct minimal profiles are disjoint.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary

variable {I : Type*} [Finite I] {C : Set (Set I)} {R P S : Set I} {x y : I} {k : ℕ}

private theorem occupied_budget (u : UnionClosed C) (e : ∅ ∈ C) (r : R ∈ C)
    (m : ∀ z ∈ R, frequency C z ≤ (profiles C R).ncard + k)
    (p : P ∈ minimalProfiles C R) :
    (marks C P \ insert R (profiles C R)).ncard ≤ k := by
  let A := insert R (profiles C R \ {P})
  have n : R ∉ profiles C R := no_profile_above Set.Subset.rfl
  have nonzero := (Set.ncard_pos (Set.toFinite _)).mpr ⟨P,p.1⟩
  have a : A.ncard = (profiles C R).ncard := by
    rw [Set.ncard_insert_of_notMem (show R ∉ profiles C R \ {P} from fun b => n b.1),
      Set.ncard_sdiff_singleton_of_mem p.1]
    omega
  have g : (marks C P).ncard ≤ (profiles C R).ncard + k := by
    obtain ⟨z,q,rfl⟩ := p.1
    have l : marks C (lastNo C z) ⊆ affirmative C z :=
      fun _ s => ⟨s.1,by_contra fun w => s.2 ((below_lastNo s.1).mpr w)⟩
    exact (Set.ncard_le_ncard l).trans (m z q)
  have l : A ⊆ marks C P := by
    rintro S (rfl|s)
    · exact ⟨r,fun w => no_profile_above w p.1⟩
    exact ⟨profile_row u e s.1,fun w => s.2 (below_test p s.1 w)⟩
  have t : A ⊆ insert R (profiles C R) :=
    fun _ b => b.elim (fun j => Or.inl j) (fun j => Or.inr j.1)
  have h : marks C P \ insert R (profiles C R) ⊆ marks C P \ A :=
    fun _ s => ⟨s.1,fun b => s.2 (t b)⟩
  have b := Set.ncard_sdiff_add_ncard_of_subset l
  have c := Set.ncard_le_ncard h
  omega

omit [Finite I] in
private theorem trim_outside (v : x ∈ R) (p : lastNo C x ∈ minimalProfiles C R)
    (s : S ∈ marks (trimmed C x y) P) : S ∈ marks C P \ insert R (profiles C R) :=
  ⟨⟨s.1.1.1.1,s.2⟩,fun h => h.elim
    (fun g => s.1.1.1.2 ((show S = R from g).symm ▸ v)) (not_profile_trim p s.1)⟩

theorem profile_budget (u : UnionClosed C) (e : ∅ ∈ C) (r : R ∈ C)
    (m : ∀ z ∈ R, frequency C z ≤ (profiles C R).ncard + k)
    (v : x ∈ R) (w : y ∈ R) (p : lastNo C x ∈ minimalProfiles C R)
    (q : lastNo C y ∈ minimalProfiles C R) (j : lastNo C x ≠ lastNo C y)
    (t : P ∈ tests C R x y) :
    (marks (bothNo C x y) P).ncard + (marks (trimmed C x y) P).ncard +
      (marks (trimmed C y x) P).ncard ≤ k := by
  let A := marks (bothNo C x y) P
  let B := marks (trimmed C x y) P
  let D := marks (trimmed C y x) P
  have l : (A ∪ B) ∪ D ⊆ marks C P \ insert R (profiles C R) := by
    rintro S ((s|s)|s)
    · exact ⟨⟨s.1.1.1,s.2⟩,fun h => h.elim
        (fun g => s.1.1.2 ((show S = R from g).symm ▸ v)) (not_profile_zero p q j s.1)⟩
    · exact trim_outside v p s
    exact trim_outside w q s
  have a : Disjoint A B := Set.disjoint_left.mpr fun _ s b => s.1.2 b.1.1.2
  have b : Disjoint (A ∪ B) D := Set.disjoint_left.mpr fun _ h d =>
    h.elim (fun s => s.1.1.2 d.1.1.2) (fun s => s.1.1.1.2 d.1.1.2)
  have f := (Set.ncard_le_ncard l).trans (occupied_budget u e r m t.1)
  rw [Set.ncard_union_eq b,Set.ncard_union_eq a] at f
  exact f

omit [Finite I] in
private theorem joint_profile (u : UnionClosed C)
    (h : bothYes C x y ⊆ insert R (profiles C R)) (p : P ∈ minimalProfiles C R)
    {T : Set I} (s : S ∈ below (trimmed C x y) P) (t : T ∈ below (trimmed C y x) P) :
    S ∪ T = P := by
  have a : S ∪ T ∈ bothYes C x y :=
    ⟨⟨u _ s.1.1.1.1 _ t.1.1.1.1,Or.inr t.1.1.2⟩,Or.inl s.1.1.2⟩
  have l := Set.union_subset s.2 t.2
  have n : S ∪ T ≠ R := fun g => no_profile_above (g.ge.trans l) p.1
  exact below_test p ((h a).resolve_left n) l

theorem profile_packing (u : UnionClosed C)
    (h : bothYes C x y ⊆ insert R (profiles C R)) (f : 0 < k)
    (b : (trimmed C x y).ncard = k) (d : (trimmed C y x).ncard = k)
    (m : ∀ P ∈ tests C R x y, (marks (bothNo C x y) P).ncard +
      (marks (trimmed C x y) P).ncard + (marks (trimmed C y x) P).ncard ≤ k) :
    (incidence (tests C R x y) (bothNo C x y)).ncard ≤ k ∧
      ((incidence (tests C R x y) (bothNo C x y)).ncard = k →
        ∀ P ∈ tests C R x y, (marks (trimmed C x y) P).ncard = 0 ∨
          (marks (trimmed C y x) P).ncard = 0) := by
  refine packing f b d m (fun P p Q q S s T t a g => ?_)
  exact (joint_profile u h p.1 s t).symm.trans (joint_profile u h q.1 a g)

#print axioms profile_budget
#print axioms profile_packing

end GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary
