import GaloisForLFunctions.HTGeometry.Distinctions.Families.RemainingTests

/-!
# A strict row barrier by packing opposite rectangles

In a least failing principal restriction let n count distinct active
columns, M be the largest frequency and N the number of rows. Then
3M ≥ N + 2n. Equivalently N ≥ 4n + 3(N − 2M). A violation would force
the 11 cell of a suitable pair to consist only of the maximal negative
profiles other than the two inspected ones, together with the top.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

namespace Boundary

variable {I : Type*} [Finite I] {C : Set (Set I)} {R : Set I} {x y : I}

private theorem tight_counts {N M m n a b c d : ℕ}
    (r : 3 ≤ n) (p : n ≤ d + 1) (q : m ≤ M)
    (f : M = d + c) (g : m = d + b) (w : N = M + (b + a))
    (v : 2 * M < N) (l : a ≤ b) (h : 3 * M < N + 2 * n) :
    n = d + 1 ∧ b = c ∧ n ≤ a ∧ b - 1 ≤ a ∧
      0 < b - 1 ∧ M = n + (b - 1) ∧ M < b + c := by
  omega

private theorem many_zeros (u : UnionClosed C) (e : ∅ ∈ C)
    (l : ∀ S ∈ C, S ⊆ R) (n : ∀ i, ¬ Abundant C i)
    (p : x ∈ R) (a : (profiles C R).ncard ≤ (bothNo C x y).ncard)
    (b : 3 ≤ (profiles C R).ncard) : 4 ≤ (bothNo C x y).ncard := by
  have z : ∅ ∈ bothNo C x y := ⟨⟨e,Set.notMem_empty _⟩,Set.notMem_empty _⟩
  have w := Set.ncard_sdiff_singleton_of_mem z
  have t : 0 < (bothNo C x y \ {∅}).ncard := by omega
  obtain ⟨S,s,m⟩ := (Set.ncard_pos (Set.toFinite _)).mp t
  have r := three_profiles u e n s.1.1 (Set.nonempty_iff_ne_empty.mpr m)
  have v : profiles C S ⊂ profiles C R :=
    ⟨Set.image_mono (l S s.1.1),fun q => no_profile_above (on_zero s).1 (q ⟨x,p,rfl⟩)⟩
  have d := Set.ncard_lt_ncard v
  omega

/-- Only the winning restriction at the chosen maximum is needed. -/
theorem strict_count (u : UnionClosed C) (e : ∅ ∈ C) (r : R ∈ C)
    (l : ∀ S ∈ C, S ⊆ R) (n : ∀ i, ¬ Abundant C i) (v : x ∈ R)
    (m : ∀ z ∈ R, frequency C z ≤ frequency C x)
    (w : ∃ y ∈ R, y ≠ x ∧ Abundant (negative C x) y) :
    C.ncard + 2 * (profiles C R).ncard ≤ 3 * frequency C x := by
  obtain ⟨y,t,h,q,j⟩ := win_profile u e w
  have p := minimal_of_frequency u e v (fun i g _ => m i g)
  obtain ⟨f,d⟩ := profile_lower u e r v t p q j
  have b := split_no C x y
  have c := split_yes C y x
  rw [bothYes_symm] at c
  have a := frequency_add_negative C x
  rw [← b] at a
  change (negative C x).ncard ≤ 2 * (opposite C x y).ncard at h
  have g := three_profiles u e n r ⟨x,v⟩
  by_contra z
  obtain ⟨d',s,lo,hi,gt,eq,st⟩ := tight_counts g f (m _ t) (split_yes C x y).symm
    c.symm a.symm (lt_of_not_ge (n x)) (by omega) (lt_of_not_ge z)
  have b' : (trimmed C x y).ncard = (opposite C x y).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem (maximal_opposite u e p q j)
  have c' : (trimmed C y x).ncard = (opposite C x y).ncard - 1 :=
    (Set.ncard_sdiff_singleton_of_mem (maximal_opposite u e q p j.symm)).trans
      (congrArg (fun i : ℕ => i - 1) s.symm)
  exact hi.not_gt (strict_rectangle_bound u e r l v t p q j
    (fun i t => (m i t).trans eq.le) (fun i t => lt_of_le_of_lt (m i t) st)
    (d d') gt b' c' (many_zeros u e l n v lo g))

#print axioms strict_count

end Boundary

variable {I J : Type*} [Finite I] {C : Set (Set I)} {S : Set I}

/-- The support R belongs to the original table. Frequencies and
profile counts in the bound are measured inside its principal ideal. -/
theorem strict_principal_bound (u : UnionClosed C) (e : ∅ ∈ C)
    (s : S ∈ C) (b : S.Nonempty) (n : ∀ i, ¬ Abundant C i) :
    ∃ R ∈ C, R.Nonempty ∧ (∀ i, ¬ Abundant (below C R) i) ∧
      4 * (profiles (below C R) R).ncard + 3 ≤ (below C R).ncard ∧
      ∃ x ∈ R, (∀ z ∈ R, frequency (below C R) z ≤ frequency (below C R) x) ∧
        (below C R).ncard + 2 * (profiles (below C R) R).ncard ≤
          3 * frequency (below C R) x ∧
        4 * (profiles (below C R) R).ncard + 3 * shortfall (below C R) x ≤
          (below C R).ncard := by
  obtain ⟨R,r,a,f,w⟩ := least_restriction u e s b n
  obtain ⟨x,p,m⟩ := Set.exists_max_image R (frequency (below C R)) (Set.toFinite _) a
  have h := Boundary.strict_count (u.below R) (below_empty e R) ⟨r,Set.Subset.rfl⟩
    (fun _ v => v.2) f p m (w x p)
  obtain ⟨q,j⟩ := shortfall_eq (f x)
  exact ⟨R,r,a,f,by omega,x,p,m,h,by omega⟩

/-- Unconditional alternatives for an arbitrary incidence list. -/
theorem row_alternatives (G : J → Set I) :
    (∀ j, G j = ∅) ∨ (∃ i, Abundant (generated G) i) ∨
      ∃ R ∈ generated G, R.Nonempty ∧
        4 * (profiles (below (generated G) R) R).ncard + 3 ≤ (below (generated G) R).ncard ∧
        ∃ x ∈ R, (∀ z ∈ R, frequency (below (generated G) R) z ≤
            frequency (below (generated G) R) x) ∧
          4 * (profiles (below (generated G) R) R).ncard +
            3 * shortfall (below (generated G) R) x ≤ (below (generated G) R).ncard := by
  refine or_iff_not_imp_left.mpr fun f => or_iff_not_imp_left.mpr fun l => ?_
  have b : ∃ j, (G j).Nonempty := by
    by_contra w
    exact f (fun j => Set.not_nonempty_iff_eq_empty.mp fun p => w ⟨j,p⟩)
  obtain ⟨j,r⟩ := b
  obtain ⟨R,s,m,_,v,x,p,q,_,h⟩ := strict_principal_bound (generated_closed G)
    (empty_generated G) (generator G j) r (fun i v => l ⟨i,v⟩)
  exact ⟨R,s,m,v,x,p,q,h⟩

#print axioms strict_principal_bound
#print axioms row_alternatives

end GaloisForLFunctions.HTGeometry.Distinctions.Families
