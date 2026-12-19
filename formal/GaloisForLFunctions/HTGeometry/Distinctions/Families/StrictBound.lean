import GaloisForLFunctions.HTGeometry.Distinctions.Families.OverlappingTriples

/-!
# Strictly more than a minimum cover

An equality obstruction in one exterior can be real. Over the whole
table it is impossible if all columns of the row are below half.
Either all middles are active, giving a stronger bound by direct count,
or some circle has two obstructions and cover equality is impossible.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C : Set (Set I)} {K R S : Set I} {x i y : I}

def centred (C : Set (Set I)) (K : Set I) (i : I) :=
  {t ∈ blocked C K | (t 1).val = i}

variable [Finite I]

private theorem make_triple (u : UnionClosed C) (s : S ∈ C) (r : insert i S ∉ C)
    (a : x ∈ K) (b : i ∈ K) (c : y ∈ K) (d : x ≠ i)
    (p : x ∉ S) (q : i ∉ S) (v : y ∈ S) :
    ∃ t ∈ centred C K i, (t 0).val = x ∧ (t 2).val = y := by
  have xy : x ≠ y := fun e => p (e.symm ▸ v)
  have iy : i ≠ y := fun e => q (e.symm ▸ v)
  let t := triple (K := K) ⟨x,a⟩ ⟨i,b⟩ ⟨y,c⟩ (fun e => d (congrArg Subtype.val e))
    (fun e => xy (congrArg Subtype.val e)) (fun e => iy (congrArg Subtype.val e))
  exact ⟨t,⟨(obstructs_iff u).mpr ⟨_,s,p,q,v,r⟩,rfl⟩,rfl,rfl⟩

/-- A refusal at i supplies at least k−2 distinct blocked triples centred
at i. Vary the final position among the yeses and the first among the noes. -/
theorem centred_lower (u : UnionClosed C) (l : R ⊆ K) (p : i ∈ R)
    (a : Refuses C K R i S) : K.ncard - 2 ≤ (centred C K i).ncard := by
  obtain ⟨x,m,b,q⟩ := a.inactive
  obtain ⟨y,n,v⟩ := a.active
  have w := a.missing (l p)
  have d : i ≠ y := fun e => w (e.symm ▸ v)
  let A := K \ {i,y}
  let read (t : Triple K) := if (t 2).val = y then (t 0).val else (t 2).val
  have place (j) (h : j ∈ A) : ∃ t ∈ centred C K i, read t = j := by
    by_cases g : j ∈ S
    · obtain ⟨t,r,_,e⟩ := make_triple u a.1.1 a.2 (l m) (l p) h.1 b q w g
      have ne : j ≠ y := fun f => h.2 (Or.inr f)
      exact ⟨_,r,by unfold read; rw [e,if_neg ne]⟩
    have f : j ≠ i := fun e => h.2 (Or.inl e)
    obtain ⟨t,r,e,k⟩ := make_triple u a.1.1 a.2 h.1 (l p) (l n) f g w v
    exact ⟨_,r,by unfold read; rw [k,if_pos rfl,e]⟩
  choose f g t using place
  let code : A → centred C K i := fun j => ⟨_,g j j.property⟩
  have z : A.ncard ≤ (centred C K i).ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective code fun j k e => Subtype.ext
      ((t j j.property).symm.trans ((congrArg (fun v => read v.val) e).trans (t k k.property)))
  unfold A at z
  rw [Set.ncard_sdiff (Set.insert_subset (l p) (Set.singleton_subset_iff.mpr (l n))),
    Set.ncard_pair d] at z
  exact z

/-- Counts from different middles are disjoint. -/
theorem refusal_width (u : UnionClosed C) (l : R ⊆ K)
    (h : ∀ i ∈ R, ∃ S, Refuses C K R i S) :
    R.ncard * (K.ncard - 2) ≤ (blocked C K).ncard := by
  let F (i : R) := centred C K i
  let f : ((i : R) × F i) → blocked C K := fun t => ⟨_,t.2.property.1⟩
  have inj : Function.Injective f := by
    rintro ⟨i,⟨s,a,b⟩⟩ ⟨j,⟨t,c,d⟩⟩ q
    have e : s = t := congrArg Subtype.val q
    subst t
    have r : i = j := Subtype.ext (b.symm.trans d)
    subst j
    rfl
  have m := Nat.card_le_card_of_injective f inj
  letI := Fintype.ofFinite R
  rw [Nat.card_sigma,Nat.card_coe_set_eq] at m
  have v (i : R) : K.ncard - 2 ≤ Nat.card (F i) := by
    obtain ⟨_,a⟩ := h i i.property
    rw [Nat.card_coe_set_eq]
    exact centred_lower u l i.property a
  have d := Finset.sum_le_sum (s := Finset.univ) fun i _ => v i
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
    smul_eq_mul] at d
  exact d.trans m

/-- A blocked triple in a fixed exterior remains blocked globally, since
the insertion does not change that exterior. -/
theorem blocked_fibre (u : UnionClosed C) (K B : Set I) :
    blocked (fibre C K B) K ⊆ blocked C K := by
  intro t a
  obtain ⟨S,⟨s,e⟩,p,q,v,n⟩ := (obstructs_iff (u.section K B)).mp
    (show Obstructs _ (t 0).val (t 1).val (t 2).val from a)
  exact (obstructs_iff u).mpr ⟨_,s,p,q,v,fun w => n
    ⟨w,by rw [Set.insert_sdiff_of_mem _ (t 1).property,e]⟩⟩

/-- Every circular order is obstructed. Either every middle contributes
k−2 triples or one circular order is obstructed at two different positions. -/
theorem many_or_overlap (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (n : ∀ i ∈ K, ¬ Abundant C i) :
    Covers (blocked C K) ∧
      (K.ncard * (K.ncard - 2) ≤ (blocked C K).ncard ∨ ∃ z ∈ K, Overlap C K z) := by
  constructor
  · obtain ⟨B,h⟩ := covering_fibre u k p n
    intro σ v
    obtain ⟨t,m,r⟩ := h σ v
    exact ⟨_,blocked_fibre u _ _ m,r⟩
  obtain ⟨R,l,m,_,h⟩ := refusal_core u k p n
  by_cases d : K ⊆ R
  · have e := Set.Subset.antisymm d l
    subst R
    exact Or.inl (refusal_width u l h)
  obtain ⟨z,q,v⟩ := Set.not_subset.mp d
  exact Or.inr ⟨z,q,overlap_outside u l m q v h⟩

/-- Equality in the circular covering bound is globally impossible under
simultaneous strict shortfall at all the columns of a nonempty row. -/
theorem strict_obstruction (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (n : ∀ i ∈ K, ¬ Abundant C i) :
    (K.ncard - 1) * (K.ncard - 2) < (blocked C K).ncard := by
  have a := (obstruction_count u k p n).1
  obtain ⟨h,b|⟨z,_,σ,s,d,t,e,m,r,_,v⟩⟩ := many_or_overlap u k p n
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) b
  obtain ⟨l,g⟩ := cover_bound h
  exact lt_of_le_of_ne l fun q => v (g q.symm σ s d t e m r)

/-- A minimum obstruction cover still forces an abundant column, even
though no single circle can pass the elementary growth test. -/
theorem abundant_at_bound (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (a : (blocked C K).ncard ≤ (K.ncard - 1) * (K.ncard - 2)) :
    ∃ i ∈ K, Abundant C i := by
  by_contra! n
  exact a.not_gt (strict_obstruction u k p n)

/-- All failed triples may share any one prescribed position, including
the inserted answer, the preceding no, or the following yes. -/
theorem abundant_of_fixed_position (u : UnionClosed C) (k : K ∈ C) (y : K) (j : Fin 3)
    (a : ∀ t ∈ blocked C K, t j = y) : ∃ i ∈ K, Abundant C i := by
  have p : K.Nonempty := ⟨_,y.property⟩
  by_cases h : 2 < K.ncard
  · apply abundant_at_bound u k p
    rw [← ending_count y h]
    let f := Equiv.swap j (2 : Fin 3)
    refine Set.ncard_le_ncard_of_injOn (fun t : Triple K => f.toEmbedding.trans t) ?_ ?_
    · intro t m
      change t (Equiv.swap j 2 2) = y
      rw [Equiv.swap_apply_right,a _ m]
    intro s _ t _ e
    apply Function.Embedding.ext
    intro i
    obtain ⟨r,rfl⟩ := f.surjective i
    exact congrArg (fun g : Triple K => g r) e
  exact abundant_of_small u k p (Nat.le_of_not_gt h)

#print axioms centred_lower
#print axioms refusal_width
#print axioms blocked_fibre
#print axioms many_or_overlap
#print axioms strict_obstruction
#print axioms abundant_at_bound
#print axioms abundant_of_fixed_position

end GaloisForLFunctions.HTGeometry.Distinctions.Families
