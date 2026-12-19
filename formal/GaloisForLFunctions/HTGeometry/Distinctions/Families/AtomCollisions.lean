import GaloisForLFunctions.HTGeometry.Distinctions.Families.MaximalNegatives

/-!
# Every distinct column on an atom costs a collision

For x on the atom K, compare the rows missing both x,y with the
distinct images of 01 rows after adjoining K. The difference must
pay for every distinct occurrence profile on K if no column of K
or y is abundant.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} [Finite I] {C : Set (Set I)} {K : Set I} {x y : I}

omit [Finite I] in
private theorem residual_images (u : UnionClosed C) (k : K ∈ C) (p : x ∈ K) (y : I) :
    adjoined C x y K ⊆ residual C (insert y K) x y :=
  fun _ a => ⟨adjoined_rows u k p y a,
    no_profile_above (Set.insert_subset (adjoined_rows u k p y a).2 (in_adjoined a))⟩

/-- When y lies outside K its profile is new. When it lies inside K,
the atom itself supplies an unused 11 row. -/
theorem atom_reserve (u : UnionClosed C) (k : K ∈ atoms C) (p : x ∈ K) (y : I) :
    (profiles C K).ncard + (adjoined C x y K).ncard + 1 ≤
      (profiles C (insert y K)).ncard + (residual C (insert y K) x y).ncard := by
  have l := residual_images u k.1 p y
  by_cases q : y ∈ K
  · have t : K ∈ residual C (insert y K) x y :=
      ⟨⟨⟨k.1,p⟩,q⟩,no_profile_above (Set.insert_subset q Set.Subset.rfl)⟩
    have g := Set.ncard_lt_ncard (show adjoined C x y K ⊂ residual C (insert y K) x y from
      ⟨l,fun h => atom_not_adjoined k p y (h t)⟩)
    rw [Set.insert_eq_of_mem q] at g ⊢
    omega
  have a := Set.ncard_le_ncard l
  have n : lastNo C y ∉ profiles C K := no_profile_above ((below_lastNo k.1).mpr q)
  have b : (profiles C (insert y K)).ncard = (profiles C K).ncard + 1 := by
    rw [profiles,Set.image_insert_eq]
    exact Set.ncard_insert_of_notMem n
  omega

/-- A local bound for an arbitrary incidence table, expressed as a
vote count at one of the inspected columns. -/
theorem atom_votes (u : UnionClosed C) (e : ∅ ∈ C)
    (k : K ∈ atoms C) (p : x ∈ K) (y : I) :
    ∃ z ∈ insert y K, (profiles C K).ncard + (adjoined C x y K).ncard + C.ncard ≤
      (bothNo C x y).ncard + 2 * frequency C z + 1 := by
  obtain ⟨z,v,h⟩ := Set.exists_max_image (insert y K) (frequency C)
    (Set.toFinite _) ⟨y,Set.mem_insert _ _⟩
  have a := two_column_bound u e h (show x ∈ insert y K from Or.inr p) (Set.mem_insert y K)
  have b := atom_reserve u k p y
  exact ⟨z,v,by omega⟩

theorem atom_gain_cost (u : UnionClosed C) (e : ∅ ∈ C)
    (n : ∀ i, ¬ Abundant C i) (k : K ∈ atoms C)
    (p : x ∈ K) (a : Abundant (negative C x) y) :
    (profiles C K).ncard + gain C x y ≤ unionLoss C x y K := by
  obtain ⟨z,_,v⟩ := atom_votes u e k p y
  have r := (gain_cells (n y) a).1
  have m := n z
  unfold Abundant at m
  change _ ≤ (opposite C x y).ncard - (adjoined C x y K).ncard
  omega

/-- Every pair of columns must miss some row meeting K. If they
hit every such row, adjoining K is injective on the 00 rows. -/
theorem third_profile (u : UnionClosed C) (e : ∅ ∈ C) (k : K ∈ C)
    (p : x ∈ K) (q : y ∈ K) (v : ¬ Abundant C x) (w : ¬ Abundant C y) :
    ∃ z ∈ K, lastNo C z ≠ lastNo C x ∧ lastNo C z ≠ lastNo C y := by
  by_contra h
  have blank (S) (s : S ∈ bothNo C x y) : S ∩ K ⊆ ∅ := by
    intro z b
    have g : S ∈ affirmative C z := ⟨s.1.1,b.1⟩
    exact (h ⟨z,b.2,fun a => s.1.2 (((lastNo_eq_iff u e).mp a).le g).2,
      fun a => s.2 (((lastNo_eq_iff u e).mp a).le g).2⟩).elim
  apply (rare_cells v w).not_ge
  refine Set.ncard_le_ncard_of_injOn (fun S => S ∪ K) (fun _ s =>
    ⟨⟨u _ s.1.1 _ k,Or.inr p⟩,Or.inr q⟩) ?_
  intro S s T t f
  exact (Set.union_sdiff_cancel_right (blank _ s)).symm.trans
    ((congrArg (fun R => R \ K) f).trans (Set.union_sdiff_cancel_right (blank _ t)))

theorem three_profiles (u : UnionClosed C) (e : ∅ ∈ C)
    (n : ∀ i, ¬ Abundant C i) (k : K ∈ C) (m : K.Nonempty) :
    3 ≤ (profiles C K).ncard := by
  obtain ⟨x,p⟩ := m
  obtain ⟨y,q,b,_⟩ := third_profile u e k p p (n x) (n x)
  obtain ⟨z,r,t,g⟩ := third_profile u e k p q (n x) (n y)
  have l : {lastNo C y,lastNo C x} ⊂ profiles C K := by
    refine ⟨?_,fun h => ?_⟩
    · rintro _ (rfl|rfl)
      · exact ⟨y,q,rfl⟩
      exact ⟨x,p,rfl⟩
    exact (h (show lastNo C z ∈ profiles C K from ⟨z,r,rfl⟩)).elim g t
  have a := Set.ncard_lt_ncard l
  rw [Set.ncard_pair b] at a
  exact a

theorem three_atom_collisions (u : UnionClosed C) (e : ∅ ∈ C) (n : ∀ i, ¬ Abundant C i)
    (k : K ∈ atoms C) (p : x ∈ K) (a : Abundant (negative C x) y) :
    3 + gain C x y ≤ unionLoss C x y K :=
  (Nat.add_le_add (three_profiles u e n k.1 k.2.1) (Nat.le_refl _)).trans
    (atom_gain_cost u e n k p a)

#print axioms atom_reserve
#print axioms atom_votes
#print axioms atom_gain_cost
#print axioms third_profile
#print axioms three_profiles
#print axioms three_atom_collisions

end GaloisForLFunctions.HTGeometry.Distinctions.Families
