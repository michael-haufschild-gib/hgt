import GaloisForLFunctions.HTGeometry.Distinctions.TheUnchangedGroupCount
import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# How many minimum signed differences?

Splitting according to whether a new site is a group on its own
gives the recurrence for Stirling numbers of the second kind.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset

variable {V : Type*} [Fintype V] {d : ℕ}
  {P Q : Set (Set V)} {A B C D E : Set V} {i j : V}

omit [Fintype V] in
theorem absent (n : i ∉ A) (h : P ∈ inside A d) : {i} ∉ P := by
  intro g
  exact n (h.2 _ g rfl)

theorem new_site (n : i ∉ A) (h : P ∈ inside A d) :
    insert {i} P ∈ inside (insert i A) (d+1) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rintro _ (rfl|a)
    · exact ⟨i,rfl⟩
    exact h.1.1.1 _ a
  · rintro B (rfl|a) C (rfl|b) j r t
    · rfl
    · exact (n (h.2 _ b ((show j = i from r) ▸ t))).elim
    · exact (n (h.2 _ a ((show j = i from t) ▸ r))).elim
    exact h.1.1.2 _ a _ b _ r t
  · rw [Set.ncard_insert_of_notMem (absent n h), h.1.2]
  rintro C (rfl|a) j t
  · exact .inl t
  exact .inr (h.2 _ a t)

omit [Fintype V] in
theorem remove_site (h : P ∈ inside (insert i A) (d+1)) (e : {i} ∈ P) :
    P \ {{i}} ∈ inside A d := by
  refine ⟨⟨⟨fun _ a => h.1.1.1 _ a.1,
    fun _ a _ b => h.1.1.2 _ a.1 _ b.1⟩,?_⟩,?_⟩
  · rw [Set.ncard_sdiff_singleton_of_mem e,h.1.2,Nat.add_sub_cancel]
  intro C a j b
  exact (h.2 _ a.1 b).resolve_left fun k =>
    a.2 (h.1.1.2 _ a.1 _ e _ b k)

theorem count_insertions (n : i ∉ A) (d : ℕ) :
    (inside (insert i A) (d+1)).ncard =
      (d+2) * (inside A (d+1)).ncard + (inside A d).ncard := by
  let add := fun P : Set (Set V) => insert ({i} : Set V) P
  have e : inside (insert i A) (d+1) = stay i A (d+1) ∪ add '' inside A d := by
    apply Set.ext
    intro P
    constructor
    · intro g
      by_cases h : {i} ∈ P
      · exact .inr ⟨_,remove_site g h,Set.insert_sdiff_self_of_mem h⟩
      exact .inl ⟨g,h⟩
    rintro (h|⟨P,h,rfl⟩)
    · exact h.1
    exact new_site n h
  have o : Disjoint (stay i A (d+1)) (add '' inside A d) := by
    apply Set.disjoint_left.mpr
    rintro _ g ⟨P,_,rfl⟩
    exact g.2 (.inl rfl)
  have b : Set.InjOn add (inside A d) := by
    intro P h Q g a
    apply Set.ext
    intro C
    by_cases c : C = {i}
    · subst C
      exact iff_of_false (absent n h) (absent n g)
    have l := Set.ext_iff.mp a C
    simpa only [add,Set.mem_insert_iff,c,false_or] using l
  rw [e,Set.ncard_union_eq o,stay_count n,b.ncard_image]

theorem count_zero (A : Set V) : inside A 0 = {∅} := by
  apply Set.ext; intro P
  constructor
  · exact fun h => (Set.ncard_eq_zero (Set.toFinite P)).mp h.1.2
  rintro rfl
  exact ⟨⟨⟨fun _ h => h.elim,fun _ h => h.elim⟩,Set.ncard_empty _⟩,fun _ h => h.elim⟩

omit [Fintype V] in
theorem no_sites (d : ℕ) : inside (∅ : Set V) (d+1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro P h
  have e : P = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro C p
    obtain ⟨i,l⟩ := h.1.1.1 _ p
    exact h.2 C p l
  have q := h.1.2
  rw [e,Set.ncard_empty] at q
  omega

/-- Unused sites go in the block containing one additional distinguished symbol. -/
theorem partial_partitions (A : Set V) (d : ℕ) :
    (inside A d).ncard = Nat.stirlingSecond (A.ncard+1) (d+1) := by
  induction A, Set.toFinite A using Set.Finite.induction_on generalizing d with
  | empty =>
    cases d with
    | zero => rw [count_zero,Set.ncard_singleton,Nat.stirlingSecond_one_right]
    | succ d =>
      rw [no_sites,Set.ncard_empty,Set.ncard_empty,Nat.stirlingSecond_eq_zero_of_lt (by omega)]
  | @insert i A n _ ih =>
    cases d with
    | zero => rw [count_zero,Set.ncard_singleton,Nat.stirlingSecond_one_right]
    | succ d =>
      rw [count_insertions n,Set.ncard_insert_of_notMem n,ih,ih,
        Nat.stirlingSecond_succ_succ (A.ncard+1) (d+1)]

theorem arrangements_count (V : Type*) [Fintype V] (d : ℕ) :
    (arrangements V d).ncard = Nat.stirlingSecond (Fintype.card V+1) (d+1) := by
  have e : inside (Set.univ : Set V) d = arrangements V d := by
    apply Set.ext; intro P
    exact ⟨fun h => h.1,fun h => ⟨h,fun _ _ => Set.subset_univ _⟩⟩
  rw [← e,partial_partitions,Set.ncard_univ,Nat.card_eq_fintype_card]

theorem signed_count (h : d ≤ Fintype.card V) :
    (firsts V d).ncard =
      Nat.stirlingSecond (Fintype.card V+1) (d+1) * (2^(Fintype.card V-d)*2) := by
  rw [count_all h,arrangements_count]

#print axioms absent
#print axioms new_site
#print axioms remove_site
#print axioms count_insertions
#print axioms count_zero
#print axioms no_sites
#print axioms partial_partitions
#print axioms arrangements_count
#print axioms signed_count

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
