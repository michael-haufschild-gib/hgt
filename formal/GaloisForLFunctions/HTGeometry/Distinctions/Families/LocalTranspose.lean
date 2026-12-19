import GaloisForLFunctions.HTGeometry.Distinctions.Families.GeneratorDuality

/-!
# A one-column test on pairs of transposed rows

It is enough to recover rows missing one column. On the transpose
side only unions involving its occurrence set need to be checked.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {G : I → Set I} {C : Set (Set I)} {i j : I} {S : Set I}

def Anchored (C : Set (Set I)) (G : I → Set I) (j : I) :=
  ∀ x, transpose G j ∪ transpose G x ∈ C

/-- The part of the generator table used to recover negative answers. -/
def codes (C : Set (Set I)) (G : I → Set I) (j : I) :=
  denied G '' negative C j

theorem codes_cover (R : Set I) (r : R ∈ codes C G j) : transpose G j ⊆ R := by
  obtain ⟨S,t,rfl⟩ := r
  exact denied_of_missing G t.2

theorem codes_count (h : negative C j ⊆ generated G) :
    (codes C G j).ncard = (negative C j).ncard :=
  Set.InjOn.ncard_image (fun _ s _ t p => denied_injective G (h s) (h t) p)

variable [Finite I]

/-- If all pairs associated to missing columns belong to C, so does the
whole failed-generator record. This direction needs no generator hypothesis. -/
theorem denied_of_pairs (u : UnionClosed C) (n : j ∉ S)
    (a : ∀ x, x ∉ S → transpose G j ∪ transpose G x ∈ C) : denied G S ∈ C := by
  let A := {T ∈ C | T ⊆ denied G S}
  have start : transpose G j ∈ C := by
    have t := a _ n
    rwa [Set.union_self] at t
  obtain ⟨T,⟨t,l⟩,r⟩ := (Set.toFinite A).exists_maximal
    ⟨_,start,denied_of_missing G n⟩
  have e : denied G S ⊆ T := by
    intro i q
    obtain ⟨x,b,d⟩ := Set.not_subset.mp q
    have w : T ∪ (transpose G j ∪ transpose G x) ∈ A :=
      ⟨u _ t _ (a x d),Set.union_subset l
        (Set.union_subset (denied_of_missing G n) (denied_of_missing G d))⟩
    exact r w Set.subset_union_left (Or.inr (Or.inr b))
  exact Set.Subset.antisymm l e ▸ t

theorem Anchored.inside (a : Anchored C G j) (u : UnionClosed C) : codes C G j ⊆ C := by
  rintro _ ⟨S,s,rfl⟩
  exact denied_of_pairs u s.2 (fun x _ => a x)

/-- Conversely every pair is realized. Maximise a row while withholding
the two selected columns. It then contains every generator missing both. -/
theorem pair_in_codes (u : UnionClosed C) (z : ∅ ∈ C) (h : ∀ i, G i ∈ C) (j x : I) :
    transpose G j ∪ transpose G x ∈ codes C G j := by
  let A := {S ∈ C | j ∉ S ∧ x ∉ S}
  obtain ⟨T,⟨t,n,m⟩,r⟩ := (Set.toFinite A).exists_maximal
    ⟨_,z,Set.notMem_empty _,Set.notMem_empty _⟩
  refine ⟨_,⟨t,n⟩,Set.Subset.antisymm ?_
    (Set.union_subset (denied_of_missing G n) (denied_of_missing G m))⟩
  intro i p
  by_contra q
  have w : T ∪ G i ∈ A := ⟨u _ t _ (h i),fun b => q (Or.inl (b.resolve_left n)),
    fun b => q (Or.inr (b.resolve_left m))⟩
  exact p (Set.subset_union_right.trans (r w Set.subset_union_left))

theorem anchored_iff (u : UnionClosed C) (z : ∅ ∈ C) (h : ∀ i, G i ∈ C) :
    Anchored C G j ↔ codes C G j ⊆ C :=
  ⟨fun a => a.inside u,fun a x => a (pair_in_codes u z h j x)⟩

/-- Exact accounting with missing code rows and unused affirmative rows.
No union closure is needed once the table determines the negative answers. -/
theorem transpose_balance (h : negative C j ⊆ generated G) (p : i ∈ transpose G j) :
    frequency C j + frequency C i + (codes C G j \ C).ncard =
      C.ncard + (affirmative C i \ codes C G j).ncard := by
  have e : codes C G j \ C = codes C G j \ affirmative C i := Set.ext fun T =>
    ⟨fun t => ⟨t.1,fun v => t.2 v.1⟩,fun t => ⟨t.1,fun b => t.2 ⟨b,codes_cover T t.1 p⟩⟩⟩
  have w (A B : Set (Set I)) : (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
    rw [← Set.ncard_union_eq (show Disjoint (A \ B) (A ∩ B) from
      Set.disjoint_left.mpr fun _ a b => a.2 b.2),Set.sdiff_union_inter]
  have a := w (codes C G j) (affirmative C i)
  have b := w (affirmative C i) (codes C G j)
  rw [Set.inter_comm] at b
  rw [e]
  have k := codes_count h
  have l := frequency_add_negative C j
  change frequency C j + (affirmative C i).ncard + _ = _
  omega

theorem abundant_of_paid_codes (h : negative C j ⊆ generated G) (p : i ∈ transpose G j)
    (b : (codes C G j \ C).ncard ≤ (affirmative C i \ codes C G j).ncard) :
    Abundant C j ∨ Abundant C i := by
  have a := transpose_balance h p
  unfold Abundant
  omega

theorem Anchored.frequency_bound (a : Anchored C G j) (u : UnionClosed C)
    (h : negative C j ⊆ generated G) :
    C.ncard ≤ frequency C j + (containing C (transpose G j)).ncard := by
  have e := frequency_add_negative C j
  have l : codes C G j ⊆ containing C (transpose G j) :=
    fun T t => ⟨a.inside u t,codes_cover T t⟩
  have b := Set.ncard_le_ncard l
  rw [codes_count h] at b
  omega

/-- One anchor proves abundance at that column or simultaneously at every
generator label meeting it. -/
theorem abundant_of_anchor (u : UnionClosed C) (h : negative C j ⊆ generated G)
    (a : Anchored C G j) :
    Abundant C j ∨ ∀ i ∈ transpose G j, Abundant C i := by
  refine or_iff_not_imp_left.mpr fun n i p => ?_
  have l : containing C (transpose G j) ⊆ affirmative C i := fun _ t => ⟨t.1,t.2 p⟩
  have b : (containing C (transpose G j)).ncard ≤ frequency C i := Set.ncard_le_ncard l
  have e := a.frequency_bound u h
  unfold Abundant at n ⊢
  omega

#print axioms codes_cover
#print axioms codes_count
#print axioms denied_of_pairs
#print axioms Anchored.inside
#print axioms pair_in_codes
#print axioms anchored_iff
#print axioms transpose_balance
#print axioms abundant_of_paid_codes
#print axioms Anchored.frequency_bound
#print axioms abundant_of_anchor

end GaloisForLFunctions.HTGeometry.Distinctions.Families
