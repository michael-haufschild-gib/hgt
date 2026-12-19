import GaloisForLFunctions.HTGeometry.Distinctions.Families.TripleCover
import GaloisForLFunctions.HTGeometry.Distinctions.Families.ForbiddenInsertions

/-!
# A quadratic restriction on exceptional union-closed families

Every nonempty row would need a single exterior whose blocked triples
meet every circle on the row. Count distinct ordered triples, independently
of how many failed insertions each triple explains.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {K : Set I} {C : Set (Set I)} {σ : Equiv.Perm I} {x : I}

/-- Distinct ordered triples for which the local insertion can fail. -/
def blocked (C : Set (Set I)) (K : Set I) : Set (Triple K) :=
  {t | Obstructs C (t 0) (t 1) (t 2)}

private theorem successive (h : σ.IsCycleOn K) (p : x ∈ K) (q : x ≠ σ (σ x)) :
    ∃ t : Triple K, σ ∈ around t ∧ (t 0).val = x ∧ (t 1).val = σ x ∧
      (t 2).val = σ (σ x) := by
  have u := h.apply_mem_iff.mpr p
  have v := h.apply_mem_iff.mpr u
  have r : x ≠ σ x := fun e => q (e.trans (congrArg σ e))
  let t := triple (K := K) ⟨x,p⟩ ⟨σ x,u⟩ ⟨σ (σ x),v⟩
    (fun e => r (congrArg Subtype.val e)) (fun e => q (congrArg Subtype.val e))
    (fun e => σ.injective.ne r (congrArg Subtype.val e))
  exact ⟨t,⟨h,rfl,rfl⟩,rfl,rfl,rfl⟩

variable [Finite I]

/-- The same exterior meets every cyclic order. -/
theorem covering_fibre (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (n : ∀ i ∈ K, ¬ Abundant C i) :
    ∃ B, Covers (blocked (fibre C K B) K) := by
  obtain ⟨B,h⟩ := common_obstruction u k p n
  refine ⟨B,fun σ a => ?_⟩
  obtain ⟨x,m,b⟩ := h _ a
  have q : x ≠ σ (σ x) := by
    obtain ⟨_,_,r,_⟩ := b
    exact fun e => r (Or.inl e.symm)
  obtain ⟨t,l,r,s,w⟩ := successive a m q
  refine ⟨t,?_,l⟩
  change Obstructs (fibre C K B) (t 0).val (t 1).val (t 2).val
  rw [r,s,w]; exact b

/-- A counterexample forces a quadratic number of distinct obstructing
triples in one fibre of each nonempty row. At equality no two of them
can occur consecutively on the same circle. -/
theorem obstruction_count (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (n : ∀ i ∈ K, ¬ Abundant C i) :
    2 < K.ncard ∧ ∃ B, let D := blocked (fibre C K B) K
      Covers D ∧ (K.ncard - 1) * (K.ncard - 2) ≤ D.ncard ∧
        (D.ncard = (K.ncard - 1) * (K.ncard - 2) →
          ∀ σ, ∀ s ∈ D, ∀ t ∈ D, σ ∈ around s → σ ∈ around t → s = t) := by
  obtain ⟨B,b⟩ := covering_fibre u k p n
  refine ⟨?_,B,b,cover_bound b⟩
  obtain ⟨σ,h,_⟩ := (Set.toFinite K).countable.exists_cycleOn
  obtain ⟨e,_,_⟩ := b σ h
  have d {j l : Fin 3} (m : j ≠ l) : (e j).val ≠ (e l).val :=
    fun v => m (e.injective (Subtype.ext v))
  exact (Set.two_lt_ncard (Set.toFinite K)).mpr
    ⟨_,(e 0).property,_,(e 1).property,_,(e 2).property,d (by decide),d (by decide),d (by decide)⟩

/-- No enumeration of cyclic orders is needed below the quadratic bound. -/
theorem abundant_of_sparse (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (a : ∀ B, (blocked (fibre C K B) K).ncard < (K.ncard - 1) * (K.ncard - 2)) :
    ∃ i ∈ K, Abundant C i := by
  by_contra! n
  obtain ⟨_,B,_,l,_⟩ := obstruction_count u k p n
  exact (a B).not_ge l

/-- The small-row case follows because a failed insertion on a circle
would require three different positions. -/
theorem abundant_of_small (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (a : K.ncard ≤ 2) : ∃ i ∈ K, Abundant C i := by
  by_contra! n
  exact a.not_gt (obstruction_count u k p n).1

/-- All triples with a prescribed final position. -/
def ending (y : K) : Set (Triple K) := {t | t 2 = y}

private theorem end_cover (y : K) (a : 2 < K.ncard) : Covers (ending y) := by
  intro σ h
  change σ.IsCycleOn K at h
  let x := σ.symm (σ.symm y)
  have p : x ∈ K := h.inv.apply_mem_iff.mpr (h.inv.apply_mem_iff.mpr y.property)
  have q : x ≠ σ (σ x) := by
    intro e
    let s := Set.toFinite K
    have v : σ.IsCycleOn (s.toFinset : Set I) := by rw [s.coe_toFinset]; exact h
    have d : s.toFinset.card ∣ 2 := (v.pow_apply_eq (s.mem_toFinset.mpr p)).mp
      (by rw [pow_two,Equiv.Perm.mul_apply]; exact e.symm)
    rw [Set.ncard_eq_toFinset_card K s] at a
    exact a.not_ge (Nat.le_of_dvd (by decide) d)
  obtain ⟨t,m,_,_,e⟩ := successive h p q
  exact ⟨t,Subtype.ext (e.trans (by unfold x; rw [σ.apply_symm_apply,σ.apply_symm_apply])),m⟩

theorem ending_count (y : K) (a : 2 < K.ncard) :
    (ending y).ncard = (K.ncard - 1) * (K.ncard - 2) := by
  let R := K \ {y.val}
  let f (t : ending y) : Fin 2 ↪ R :=
    ⟨fun i => ⟨_,(t.val i.castSucc).property,fun e =>
      (Fin.castSucc_lt_last i).ne (t.val.injective ((Subtype.ext e).trans t.property.symm))⟩,
      fun _ _ e => Fin.castSucc_injective 2 (t.val.injective
        (Subtype.ext (congrArg (fun s : R => s.val) e)))⟩
  have inj : Function.Injective f := by
    intro t s e
    refine Subtype.ext (Function.Embedding.ext fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact t.property.trans s.property.symm
    exact Subtype.ext (congrArg (fun g : Fin 2 ↪ R => (g j).val) e)
  have b := Nat.card_le_card_of_injective f inj
  letI := Fintype.ofFinite R
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_embedding_eq,
    Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at b
  have r : R.ncard = K.ncard - 1 := by
    unfold R
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr y.property),Set.ncard_singleton]
  rw [r,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_zero,
    Nat.sub_zero,mul_one,Nat.mul_comm,show K.ncard - 1 - 1 = K.ncard - 2 by omega] at b
  exact Nat.le_antisymm b (cover_bound (end_cover y a)).1

/-- The three rows empty, singleton, full attain the triple bound.
This shows sharpness for obstructing the method alone. -/
theorem sharp_cover (y : K) (a : 2 < K.ncard) :
    let F : Set (Set I) := {∅,{y.val},K}
    UnionClosed F ∧ Covers (blocked F K) ∧
      (blocked F K).ncard = (K.ncard - 1) * (K.ncard - 2) := by
  intro F
  have m : {y.val} ⊆ K := Set.singleton_subset_iff.mpr y.property
  have u : UnionClosed F := by
    rintro S (rfl|rfl|rfl) T (rfl|rfl|rfl) <;>
      simp only [Set.empty_union,Set.union_empty,Set.union_self,
        Set.union_eq_self_of_subset_left m,Set.union_eq_self_of_subset_right m] <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  have b : blocked F K = ending y := by
    ext t
    change Obstructs _ _ _ _ ↔ _
    rw [obstructs_iff u]
    constructor
    · rintro ⟨S,(rfl|rfl|rfl),n,_,p,_⟩
      · exact (Set.notMem_empty _ p).elim
      · exact Subtype.ext p
      exact (n (t 0).property).elim
    intro h
    have e : (t 2).val = y.val := congrArg Subtype.val (show t 2 = y from h)
    have d (j : Fin 3) (r : j ≠ 2) : (t j).val ≠ y.val :=
      fun z => r (t.injective (Subtype.ext (z.trans e.symm)))
    refine ⟨{y.val},Or.inr (Or.inl rfl),d 0 (by decide),d 1 (by decide),e,?_⟩
    rintro (v|v|v)
    · have q : (t 1).val ∈ insert (t 1).val ({y.val} : Set I) := Or.inl rfl
      exact Set.notMem_empty _ (v ▸ q)
    · exact d 1 (by decide) (show (t 1).val ∈ ({y.val} : Set I) by
        rw [← v]; exact Or.inl rfl)
    have l : (t 0).val ∈ insert (t 1).val ({y.val} : Set I) := by rw [v]; exact (t 0).property
    exact l.elim (fun z => (show (0 : Fin 3) ≠ 1 by decide) (t.injective (Subtype.ext z)))
      (d 0 (by decide))
  rw [b]
  exact ⟨u,end_cover y a,ending_count y a⟩

#print axioms covering_fibre
#print axioms obstruction_count
#print axioms abundant_of_sparse
#print axioms abundant_of_small
#print axioms ending_count
#print axioms sharp_cover

end GaloisForLFunctions.HTGeometry.Distinctions.Families
