import GaloisForLFunctions.HTGeometry.Distinctions.Families.UnionParity

/-!
# A cube of patterns surviving every disjoint probe

A minimal detection of the simultaneous parity obstruction gives a set
of columns. Every binary pattern there has odd weight. Each disjoint
positive probe preserves those patterns, so in every pattern class an
odd output survives. Such outputs must allow erasure.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

open Contrast.Margins

variable {I : Type*} {C : Set (Set I)} {i : I} {K D O : Set I}

/-- Unpaired negatives giving an erasable union at the chosen probe. -/
def erased (C : Set (Set I)) (i : I) (K : Set I) :=
  {S ∈ stuck C i | (S ∪ K) \ {i} ∈ C}

/-- Paired negative rows above the other positions of the probe. -/
def paired_above (C : Set (Set I)) (i : I) (K : Set I) :=
  {S ∈ negative C i | insert i S ∈ C ∧ K \ {i} ⊆ S}

private theorem probe_block (g : Disjoint D K) :
    (fun S : Set I => S ∪ K) ⁻¹' Contrast.block entry D O = Contrast.block entry D O := by
  refine Set.ext fun S => ?_
  change S ∪ K ∈ Contrast.block entry D O ↔ _
  rw [match_iff,match_iff]
  have z (j) (p : j ∈ D) : j ∈ S ∪ K ↔ j ∈ S :=
    ⟨fun v => v.resolve_right (Set.disjoint_left.mp g p),Or.inl⟩
  exact ⟨fun r j p => (z j p).symm.trans (r j p),fun r j p => (z j p).trans (r j p)⟩

theorem paired_patterns (u : UnionClosed C) (d : i ∉ D)
    (k : K ∈ affirmative C i) (g : Disjoint D K)
    (a : D ∈ shattered (erased C i K)) : D ∈ shattered (paired_above C i K) := by
  intro O
  obtain ⟨S,⟨s,z⟩,p⟩ := a O
  have q : S ∪ K ∈ Contrast.block entry D O := show S ∈
      (fun R : Set I => R ∪ K) ⁻¹' Contrast.block entry D O by rw [probe_block g]; exact p
  refine ⟨(S ∪ K) \ {i},⟨⟨z,fun v => v.2 rfl⟩,?_,
    Set.sdiff_subset_sdiff Set.subset_union_right Set.Subset.rfl⟩,?_⟩
  · rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem (show i ∈ S ∪ K from Or.inr k.2)]
    exact u _ s.1.1 _ k.1
  exact match_iff.mpr fun j m => Iff.trans
    ⟨fun r => r.1,fun p => ⟨p,fun e => d ((show j = i from e) ▸ m)⟩⟩ (match_iff.mp q j m)

section Weight

variable [Fintype I] {w : Set I → ZMod 2}

theorem detects_elsewhere (m : (Contrast.occupied w).Nonempty)
    (l : Contrast.occupied w ⊆ stuck C i) :
    Contrast.Detects entry w ({i}ᶜ : Set I) := by
  obtain ⟨S,s⟩ := m
  have e : Contrast.occupied w ∩ Contrast.block entry ({i}ᶜ : Set I) S = {S} := by
    refine Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨s,match_iff.mpr (fun _ _ => Iff.rfl)⟩,fun T t => Set.ext fun j => ?_⟩
    by_cases a : j = i
    · subst j
      exact iff_of_false (l t.1).1.2 (l s).1.2
    exact match_iff.mp t.2 j a
  refine ⟨S,fun z => ?_⟩
  rw [parity_count,e,Set.ncard_singleton,ZMod.natCast_eq_zero_iff_even] at z
  exact Nat.not_even_one z

/-- With binary readings, moving to all patterns means all classes are live. -/
theorem all_patterns_live (a : Contrast.Essential entry w D) (O : Set I) :
    Contrast.total w (Contrast.block entry D O) ≠ 0 := by
  obtain ⟨X,t⟩ := a.1
  obtain ⟨Y,p,e⟩ := a.branches.realize (show X ∈ Contrast.live entry w D from t)
    (Set.toFinite (Contrast.pattern entry D X O))
  have q : Y ∈ Contrast.block entry D O := by
    refine match_iff.mpr fun j m => ?_
    have b := Set.ext_iff.mp e ⟨j,m⟩
    change (¬ entry j X Y) ↔ ¬ entry j X O at b
    rw [entry_at,entry_at] at b
    by_cases v : j ∈ X
    · simpa only [v,true_iff,not_iff_not] using b
    simpa only [v,false_iff,not_not] using b
  rw [← Contrast.block_eq.mpr q]
  exact p

theorem erased_patterns (u : UnionClosed C)
    (l : Contrast.occupied w ⊆ stuck C i)
    (q : ∀ T ∈ rigid C i, Contrast.total w (𝒫 T) = 0)
    (a : Contrast.Essential entry w D) (k : K ∈ affirmative C i) (g : Disjoint D K) :
    D ∈ shattered (Contrast.occupied w ∩ erased C i K) := by
  intro O
  by_contra n
  have h := all_patterns_live a O
  apply h
  rw [← probe_block g,total_fibres]
  apply Finset.sum_eq_zero
  intro T t
  by_contra z
  obtain ⟨S,e,s⟩ := Contrast.weight_inside z
  change S ∪ K = T at e
  subst T
  have p : S ∈ Contrast.block entry D O := by
    rw [← probe_block g]
    change S ∪ K ∈ Contrast.block entry D O
    exact (Set.Finite.mem_toFinset _).mp t
  have r : S ∪ K ∈ rigid C i :=
    ⟨⟨u _ (l s).1.1 _ k.1,Or.inr k.2⟩,fun b => n ⟨S,⟨s,l s,b⟩,p⟩⟩
  exact z (silent_unions u l q k _ r)

end Weight

variable [Finite I]

/-- The same small cube persists for every positive probe that misses it.
Both the unpaired inputs allowing erasure and the paired negatives above
the probe must realize every pattern. -/
theorem shattered_obstruction (u : UnionClosed C) (n : ¬ Abundant C i) :
    ∃ D : Set I, i ∉ D ∧ 2 ^ D.ncard ≤ (rigid C i).ncard + 1 ∧
      D ∈ shattered (stuck C i) ∧
      ∀ K ∈ affirmative C i, Disjoint D K →
        D ∈ shattered (erased C i K) ∧ D ∈ shattered (paired_above C i K) := by
  letI := Fintype.ofFinite I
  obtain ⟨w,m,l,b,q⟩ := silent_weights (rare_unpaired.mp n) (fun T => 𝒫 T)
  obtain ⟨D,r,_,a⟩ := (detects_elsewhere m l).reduce
  have d : i ∉ D := fun v => r v rfl
  refine ⟨D,d,a.occupied_size.trans b,fun O => ?_,fun K k g => ?_⟩
  · obtain ⟨S,s,t⟩ := Contrast.weight_inside (all_patterns_live a O)
    exact ⟨S,l t,s⟩
  have e : D ∈ shattered (erased C i K) := by
    intro O
    obtain ⟨S,s,t⟩ := erased_patterns u l q a k g O
    exact ⟨S,s.2,t⟩
  exact ⟨e,paired_patterns u d k g e⟩

/-- It suffices to break one pattern on every small shattered set.
A different disjoint probe may be used for each set. -/
theorem abundant_of_pattern_probe (u : UnionClosed C)
    (p : ∀ D : Set I, i ∉ D → 2 ^ D.ncard ≤ (rigid C i).ncard + 1 →
      D ∈ shattered (stuck C i) → ∃ K ∈ affirmative C i, Disjoint D K ∧
        (D ∉ shattered (erased C i K) ∨ D ∉ shattered (paired_above C i K))) :
    Abundant C i := by
  by_contra n
  obtain ⟨D,d,b,a,h⟩ := shattered_obstruction u n
  obtain ⟨K,k,g,v⟩ := p D d b a
  exact v.elim (fun e => e (h K k g).1) (fun e => e (h K k g).2)

#print axioms paired_patterns
#print axioms detects_elsewhere
#print axioms all_patterns_live
#print axioms erased_patterns
#print axioms shattered_obstruction
#print axioms abundant_of_pattern_probe

end GaloisForLFunctions.HTGeometry.Distinctions.Families
