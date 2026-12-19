import GaloisForLFunctions.HTGeometry.Distinctions.Families.AtomCollisions

/-!
# A row count for every least failing restriction

Delete a most frequent column. Every maximal negative profile costs a
vote at any surviving column, except for the two possible overlaps in
the staircase estimate. The top row costs one more. A surviving winner
therefore imposes a linear lower bound on the number of rows.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I J : Type*} [Finite I] {C : Set (Set I)} {R S : Set I} {x y : I}

/-- The remaining vote count at every inspected column. -/
theorem after_maximum (u : UnionClosed C) (e : ∅ ∈ C) (p : x ∈ R)
    (h : ∀ t ∈ R, frequency C t ≤ frequency C x) (q : y ∈ R) :
    (profiles C R).ncard + (residual C R x y).ncard + frequency (negative C x) y ≤
      frequency C x + 2 := by
  have a := two_column_bound u e h p q
  have b := frequency_add_negative C x
  have c := split_no C x y
  change _ + (opposite C x y).ncard ≤ _
  omega

/-- This estimate is unconditional on any generated incidence table.
R is the support of all generators. -/
theorem generator_vote_bound (G : J → Set I) :
    (∀ j, G j = ∅) ∨
    ∃ x ∈ core (generated G) Set.univ,
      ∀ y ∈ core (generated G) Set.univ,
        (profiles (generated G) (core (generated G) Set.univ)).ncard +
          frequency (negative (generated G) x) y ≤ frequency (generated G) x + 1 := by
  let C := generated G
  let R := core C Set.univ
  have r : R ∈ C := core_mem (generated_closed G) (empty_generated G) _
  by_cases m : R.Nonempty
  · obtain ⟨x,p,h⟩ := Set.exists_max_image R (frequency C) (Set.toFinite _) m
    refine Or.inr ⟨x,p,fun y q => ?_⟩
    have a := after_maximum (generated_closed G) (empty_generated G) p h q
    change (profiles C R).ncard + (residual C R x y).ncard +
      frequency (negative C x) y ≤ frequency C x + 2 at a
    have t : R ∈ residual C R x y := ⟨⟨⟨r,p⟩,q⟩,no_profile_above Set.Subset.rfl⟩
    have b : 0 < (residual C R x y).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨R,t⟩
    change (profiles C R).ncard + frequency (negative C x) y ≤ frequency C x + 1
    omega
  exact Or.inl fun j => Set.not_nonempty_iff_eq_empty.mp fun ⟨i,v⟩ =>
    m ⟨i,core_at.mpr ⟨G j,generator G j,v,Set.subset_univ _⟩⟩

theorem row_count (u : UnionClosed C) (e : ∅ ∈ C) (r : R ∈ C)
    (p : x ∈ R) (q : y ∈ R) (h : ∀ t ∈ R, frequency C t ≤ frequency C x)
    (n : ¬ Abundant C x) (a : Abundant (negative C x) y) :
    4 * (profiles C R).ncard + 4 * (residual C R x y).ncard +
        3 * shortfall C x + 2 * gain C x y ≤ C.ncard + 8 ∧
      4 * (profiles C R).ncard + 3 * shortfall C x ≤ C.ncard + 4 ∧
      4 * (profiles C R).ncard ≤ C.ncard + 1 := by
  have b := after_maximum u e p h q
  change _ + (opposite C x y).ncard ≤ _ at b
  have t : R ∈ residual C R x y := ⟨⟨⟨r,p⟩,q⟩,no_profile_above Set.Subset.rfl⟩
  have c : 0 < (residual C R x y).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨R,t⟩
  have g := (gain_cells (show ¬ Abundant C y from
    fun f => n (le_trans f (Nat.mul_le_mul_left _ (h y q)))) a).1
  have d := frequency_add_negative C x
  have k := split_no C x y
  obtain ⟨v,w⟩ := shortfall_eq n
  omega

/-- The inequality concerns a single least failing principal restriction,
whose column profiles may differ from those of the ambient table. -/
theorem local_row_count (u : UnionClosed C) (e : ∅ ∈ C) (s : S ∈ C)
    (m : S.Nonempty) (n : ∀ i, ¬ Abundant C i) :
    ∃ R ∈ C, R.Nonempty ∧
      (∀ i, ¬ Abundant (below C R) i) ∧
      (∀ x ∈ R, ∃ y ∈ R, y ≠ x ∧ Abundant (negative (below C R) x) y) ∧
      4 * (profiles (below C R) R).ncard ≤ (below C R).ncard + 1 ∧
      ∃ x ∈ R, (∀ t ∈ R, frequency (below C R) t ≤ frequency (below C R) x) ∧
        ∃ y ∈ R, y ≠ x ∧ Abundant (negative (below C R) x) y ∧
          4 * (profiles (below C R) R).ncard + 4 * (residual (below C R) R x y).ncard +
            3 * shortfall (below C R) x + 2 * gain (below C R) x y ≤ (below C R).ncard + 8 := by
  obtain ⟨R,r,b,w,f⟩ := least_restriction u e s m n
  obtain ⟨x,p,h⟩ := Set.exists_max_image R (frequency (below C R)) (Set.toFinite _) b
  obtain ⟨y,q,l,a⟩ := f x p
  have t := row_count (u.below R) (below_empty e R) ⟨r,Set.Subset.rfl⟩ p q h (w x) a
  exact ⟨R,r,b,w,f,t.2.2,x,p,h,y,q,l,a,t.1⟩

/-- All inputs are arbitrary incidence lists. In the third case every
position of every surviving atom has a partner witnessing all the
displayed losses simultaneously. -/
theorem rank_alternatives (G : J → Set I) :
    (∀ j, G j = ∅) ∨ (∃ i, Abundant (generated G) i) ∨
    ∃ R ∈ generated G, R.Nonempty ∧
      4 * (profiles (below (generated G) R) R).ncard ≤ (below (generated G) R).ncard + 1 ∧
      ∀ K ∈ atoms (generated G), K ⊆ R →
        3 ≤ (profiles (below (generated G) R) K).ncard ∧
        ∀ x ∈ K, ∃ y ∈ R, y ≠ x ∧ 2 ≤ meetLoss (generated G) x y ∧
          (profiles (below (generated G) R) K).ncard + gain (below (generated G) R) x y ≤
            unionLoss (generated G) x y K ∧
          ∀ P ⊆ generated G, Set.InjOn (report P) (opposite (generated G) x y) →
            Set.InjOn (report P) (opposite (generated G) y x) →
            2 ≤ dualLoss (generated G) P x y ∧
              (y ∉ K → unionLoss (generated G) x y K ≤ dualLoss (generated G) P x y) := by
  refine or_iff_not_imp_left.mpr fun f => or_iff_not_imp_left.mpr fun l => ?_
  have b : ∃ j, (G j).Nonempty := by
    by_contra w
    exact f (fun j => Set.not_nonempty_iff_eq_empty.mp fun p => w ⟨j,p⟩)
  obtain ⟨j,r⟩ := b
  have u := generated_closed G
  have e := empty_generated G
  obtain ⟨R,ρ,m,n,q,g,_⟩ := local_row_count u e (generator G j) r (fun i v => l ⟨i,v⟩)
  refine ⟨R,ρ,m,g,fun K k d => ?_⟩
  have t := (atoms_below d).mpr k
  have v := u.below R
  have a := below_empty e R
  refine ⟨three_profiles v a n t.1 t.2.1,fun x p => ?_⟩
  obtain ⟨y,s,w,h⟩ := q x (d p)
  have o := (tie_cost v a (n x) (n y) h).trans_le (below_loss (generated G) R x y)
  have z := (shortfall_eq (n y)).1
  refine ⟨y,s,w,by omega,(atom_gain_cost v a n t p h).trans
    (unionLoss_mono (below_sub _ _) _ _ _),fun P c i j => ?_⟩
  have i' := restrict_report c R i
  have j' := restrict_report c R j
  exact ⟨(atom_dual_cost v a n h t p Set.inter_subset_right i' j').trans
    (dualLoss_below c R x y),fun r => atom_union_cost c k p r i⟩

#print axioms after_maximum
#print axioms generator_vote_bound
#print axioms row_count
#print axioms local_row_count
#print axioms rank_alternatives

end GaloisForLFunctions.HTGeometry.Distinctions.Families
