import GaloisForLFunctions.HTGeometry.Distinctions.Families.UnionParity

/-!
# A short transversal for the active union probes

On some unpaired negative row, a rare column has a small set of other
positions meeting every positive probe whose output cannot be erased.
A single transversal works for all probes at that row.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

open Contrast.Margins

variable {I : Type*} [Finite I] {U C : Set (Set I)} {i : I}

private theorem split_rows (m : 1 < U.ncard) :
    ∃ j : I, ∃ W ⊆ U, W.Nonempty ∧ 2 * W.ncard ≤ U.ncard ∧
      (∃ T ∈ U, j ∈ T) ∧
      ∀ S ∈ W, ∀ T ∈ U, (j ∈ T ↔ j ∈ S) → T ∈ W := by
  obtain ⟨S,s,T,t,g⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp m
  have e : ∃ j : I, ¬ (j ∈ S ↔ j ∈ T) :=
    by_contra fun n => g (Set.ext fun j => by_contra fun v => n ⟨j,v⟩)
  obtain ⟨j,v⟩ := e
  have a : (affirmative U j).Nonempty ∧ (negative U j).Nonempty := by
    by_cases p : j ∈ S
    · exact ⟨⟨S,s,p⟩,⟨T,t,fun q => v (iff_of_true p q)⟩⟩
    exact ⟨⟨T,t,by_contra fun q => v (iff_of_false p q)⟩,⟨S,s,p⟩⟩
  have u : affirmative U j ∪ negative U j = U := Set.ext fun R =>
    ⟨fun r => r.elim (fun b => b.1) (fun b => b.1),
      fun r => (em (j ∈ R)).elim (fun b => Or.inl ⟨r,b⟩) (fun b => Or.inr ⟨r,b⟩)⟩
  have d : Disjoint (affirmative U j) (negative U j) :=
    Set.disjoint_left.mpr fun _ b c => c.2 b.2
  have z := Set.ncard_union_eq d
  rw [u] at z
  by_cases h : 2 * (affirmative U j).ncard ≤ U.ncard
  · exact ⟨j,affirmative U j,fun _ r => r.1,a.1,h,a.1,fun _ b _ c q => ⟨c,q.mpr b.2⟩⟩
  exact ⟨j,negative U j,fun _ r => r.1,a.2,by omega,a.1,fun _ b _ c q =>
    ⟨c,fun p => b.2 (q.mp p)⟩⟩

/-- Repeatedly retain the smaller nonempty side of a separating question. -/
theorem short_identifier (m : U.Nonempty) (a : ∀ S ∈ U, i ∉ S) :
    ∃ S ∈ U, ∃ D : Set I, i ∉ D ∧ 2 ^ D.ncard ≤ U.ncard ∧
      ∀ T ∈ U, T ∈ Contrast.block entry D S → T = S := by
  generalize e : U.ncard = n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    have p := (Set.ncard_pos (Set.toFinite _)).mpr m
    by_cases r : 1 < U.ncard
    · obtain ⟨j,W,l,o,b,⟨T,t,q⟩,z⟩ := split_rows r
      obtain ⟨S,s,D,d,h,k⟩ := ih W.ncard (by omega) o (fun _ f => a _ (l f)) rfl
      refine ⟨S,l s,insert j D,fun v => v.elim (fun f => a T t (f.symm ▸ q)) d,?_,?_⟩
      · have w := Nat.pow_le_pow_right (by decide : 2 > 0) (Set.ncard_insert_le j D)
        rw [pow_succ] at w
        omega
      intro R u f
      exact k R (z S s R u (match_iff.mp f _ (Or.inl rfl)))
        (fun _ g => f _ (Or.inr g))
    obtain ⟨S,h⟩ := Set.ncard_eq_one.mp (show U.ncard = 1 by omega)
    refine ⟨S,(Set.eq_singleton_iff_unique_mem.mp h).1,∅,Set.notMem_empty _,?_,?_⟩
    · rw [Set.ncard_empty,pow_zero]
      omega
    exact fun R u _ => (Set.eq_singleton_iff_unique_mem.mp h).2 R u

/-- A column below half has a row with a short transversal of its active
probes. Any probe disjoint from the transversal gives an erasable union. -/
theorem short_transversal (u : UnionClosed C) (n : ¬ Abundant C i) :
    ∃ S ∈ stuck C i, ∃ D : Set I, i ∉ D ∧ 2 ^ D.ncard ≤ (rigid C i).ncard + 1 ∧
      ∀ K ∈ affirmative C i, Disjoint D K → (S ∪ K) \ {i} ∈ C := by
  obtain ⟨U,l,m,b,h⟩ := even_obstruction u n
  obtain ⟨S,s,D,d,r,z⟩ := short_identifier m (fun _ t => (l t).1.2)
  refine ⟨S,l s,D,d,r.trans b,fun K k g => ?_⟩
  by_contra a
  have t : S ∪ K ∈ rigid C i := ⟨⟨u _ (l s).1.1 _ k.1,Or.inr k.2⟩,a⟩
  have e : {R ∈ U | R ∪ K = S ∪ K} = {S} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨s,rfl⟩,fun R v => z R v.1 ?_⟩
    refine match_iff.mpr fun j p => ?_
    have q := Set.disjoint_left.mp g p
    have f : j ∈ R ∪ K ↔ j ∈ S ∪ K := Set.ext_iff.mp v.2 j
    exact ⟨fun y => (f.mp (Or.inl y)).resolve_right q,
      fun y => (f.mpr (Or.inl y)).resolve_right q⟩
  have v := h K k _ t
  rw [e,Set.ncard_singleton] at v
  exact Nat.not_even_one v

theorem abundant_of_probes (u : UnionClosed C)
    (p : ∀ S ∈ stuck C i, ∀ D : Set I, i ∉ D → 2 ^ D.ncard ≤ (rigid C i).ncard + 1 →
      ∃ K ∈ affirmative C i, Disjoint D K ∧ (S ∪ K) \ {i} ∉ C) :
    Abundant C i := by
  by_contra n
  obtain ⟨S,s,D,d,b,h⟩ := short_transversal u n
  obtain ⟨K,k,q,f⟩ := p S s D d b
  exact f (h K k q)

#print axioms short_identifier
#print axioms short_transversal
#print axioms abundant_of_probes

end GaloisForLFunctions.HTGeometry.Distinctions.Families
