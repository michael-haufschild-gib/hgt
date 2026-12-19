import GaloisForLFunctions.HTGeometry.Distinctions.Families.ProfilePacking

/-!
# When the area bound leaves one extra incidence

Every nonempty 00 row marks a test. If a row marks two, projection
of the remaining incidences is still onto the nonempty rows. At the
area bound, one side then has no marked rows. Uniting with that side
forces the same test to be marked throughout the nonempty 00 class.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary

variable {I : Type*} [Finite I] {A U C : Set (Set I)} {R P Q S : Set I} {x y : I} {k : ℕ}

private theorem twice_marked (e : ∅ ∈ A)
    (c : ∀ T ∈ A, T.Nonempty → ∃ V ∈ U, ¬ T ⊆ V)
    (p : P ∈ U) (q : Q ∈ U) (j : P ≠ Q)
    (s : S ∈ marks A P) (t : S ∈ marks A Q) : A.ncard ≤ (incidence U A).ncard := by
  let D := incidence U A \ {(P,S)}
  have l : A \ {∅} ⊆ Prod.snd '' D := by
    intro T w
    by_cases a : T = S
    · subst T
      exact ⟨(Q,S),⟨⟨q,t⟩,fun h => j (congrArg Prod.fst (show (Q,S) = (P,S) from h)).symm⟩,rfl⟩
    obtain ⟨V,v,n⟩ := c T w.1 (Set.nonempty_iff_ne_empty.mpr w.2)
    exact ⟨(V,T),⟨⟨v,w.1,n⟩,fun h => a (congrArg Prod.snd (show (V,T) = (P,S) from h))⟩,rfl⟩
  have b : (A \ {∅}).ncard ≤ D.ncard := (Set.ncard_le_ncard l).trans Set.ncard_image_le
  have f : (P,S) ∈ incidence U A := ⟨p,s⟩
  have m := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,f⟩
  unfold D at b
  rw [Set.ncard_sdiff_singleton_of_mem e,Set.ncard_sdiff_singleton_of_mem f] at b
  omega

private theorem fixed_side (u : UnionClosed C) (g : x ∈ R) (p : P ∈ tests C R x y)
    (s : S ∈ bothNo C x y) (h : ¬ S ⊆ Q)
    (m : (below (trimmed C x y) P).Nonempty)
    (z : (marks (trimmed C x y) Q).ncard = 0) : ¬ S ⊆ P := by
  obtain ⟨T,t,l⟩ := m
  have v : S ∪ T ∈ opposite C x y :=
    ⟨⟨u _ s.1.1 _ t.1.1.1,fun a => a.elim s.1.2 t.1.1.2⟩,Or.inr t.1.2⟩
  have a : S ∪ T = lastNo C x := by
    by_contra w
    have b : S ∪ T ∈ marks (trimmed C x y) Q :=
      ⟨⟨v,w⟩,fun f => h (Set.subset_union_left.trans f)⟩
    have g := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,b⟩
    omega
  intro n
  exact outside_test p.1 p.2.1 ⟨x,g,rfl⟩ (a.ge.trans (Set.union_subset n l))

/-- One profile marks every nonempty 00 row. At most one remaining
row of the two trimmed classes can mark that same profile. -/
theorem single_profile (u : UnionClosed C) (e : ∅ ∈ C) (l : ∀ S ∈ C, S ⊆ R)
    (gx : x ∈ R) (gy : y ∈ R)
    (h : bothYes C x y ⊆ insert R (profiles C R)) (f : 0 < k)
    (a : k ≤ (bothNo C x y).ncard) (r : 2 ≤ (bothNo C x y).ncard)
    (b : (trimmed C x y).ncard = k) (d : (trimmed C y x).ncard = k)
    (m : ∀ P ∈ tests C R x y, (marks (bothNo C x y) P).ncard +
      (marks (trimmed C x y) P).ncard + (marks (trimmed C y x) P).ncard ≤ k) :
    ∃ P ∈ tests C R x y, (∀ S ∈ bothNo C x y, S.Nonempty → ¬ S ⊆ P) ∧
      (marks (trimmed C x y) P ∪ marks (trimmed C y x) P).ncard ≤ 1 := by
  have z : ∅ ∈ bothNo C x y := ⟨⟨e,Set.notMem_empty _⟩,Set.notMem_empty _⟩
  let A := bothNo C x y \ {∅}
  have g : A.ncard = (bothNo C x y).ncard - 1 := Set.ncard_sdiff_singleton_of_mem z
  obtain ⟨T,t,w⟩ := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
  obtain ⟨P,p,o⟩ := covered l t (Set.nonempty_iff_ne_empty.mpr w)
  obtain ⟨i,j⟩ := profile_packing u h f b d m
  have α : 0 < (marks (bothNo C x y) P).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨T,t,o⟩
  have β := marks_split (trimmed C x y) P
  have γ := marks_split (trimmed C y x) P
  have δ := m P p
  have c (S) (s : S ∈ bothNo C x y) (v : S.Nonempty) : ¬ S ⊆ P := by
    obtain ⟨Q,q,n⟩ := covered l s v
    by_cases ne : P = Q
    · exact ne.symm ▸ n
    have t' : S ∪ T ∈ bothNo C x y := ⟨⟨u _ s.1.1 _ t.1.1,fun b => b.elim s.1.2 t.1.2⟩,
      fun b => b.elim s.2 t.2⟩
    have y' := twice_marked z (fun _ m => covered l m) p q ne
      (show S ∪ T ∈ marks (bothNo C x y) P from
        ⟨t',fun b => o (Set.subset_union_right.trans b)⟩)
      ⟨t',fun b => n (Set.subset_union_left.trans b)⟩
    rcases j (by omega) Q q with t₁|t₂
    · exact fixed_side u gx p s n ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) t₁
    rw [tests_comm] at p
    rw [bothNo_symm] at s
    exact fixed_side u gy p s n ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) t₂
  have t' : A ⊆ marks (bothNo C x y) P :=
    fun S s => ⟨s.1,c _ s.1 (Set.nonempty_iff_ne_empty.mpr s.2)⟩
  have j' := Set.ncard_le_ncard t'
  exact ⟨P,p,c,(Set.ncard_union_le _ _).trans (by omega)⟩

#print axioms single_profile

end GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary
