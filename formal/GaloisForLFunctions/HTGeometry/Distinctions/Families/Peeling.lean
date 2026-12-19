import GaloisForLFunctions.HTGeometry.Distinctions.Families.CountingObstructions

/-!
# Removing a column without losing simultaneous shortfall

Discard constant traces and restrict to rows missing the removed columns.
If one further column can be inserted on every new nonconstant trace,
a strict shortfall at all columns before removal implies the same after
removal. The counting argument compares two negative answers with two
affirmative answers. It does not assume closure of the restricted table.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {K R S T : Set I} {C : Set (Set I)} {i z : I}

def affirmative (C : Set (Set I)) (i : I) := {S ∈ C | i ∈ S}

def negative (C : Set (Set I)) (i : I) := {S ∈ C | i ∉ S}

/-- Restrictions on K are supported in R, with some yes and some no on R. -/
def mixed (C : Set (Set I)) (K R : Set I) :=
  {S ∈ C | S ∩ K ⊆ R ∧ (S ∩ R).Nonempty ∧ (R \ S).Nonempty}

/-- The middle column refuses insertion while some other answers remain
both positive and negative. -/
def Refuses (C : Set (Set I)) (K R : Set I) (i : I) (S : Set I) :=
  S ∈ mixed C K (R \ {i}) ∧ insert i S ∉ C

theorem Refuses.missing (a : Refuses C K R i S) (p : i ∈ K) : i ∉ S :=
  fun v => (a.1.2.1 ⟨v,p⟩).2 rfl

theorem Refuses.outside (a : Refuses C K R i S) (p : z ∈ K) (n : z ∉ R) : z ∉ S :=
  fun v => n (a.1.2.1 ⟨v,p⟩).1

theorem Refuses.active (a : Refuses C K R i S) : ∃ y ∈ R, y ∈ S := by
  obtain ⟨y,v,w⟩ := a.1.2.2.1
  exact ⟨_,w.1,v⟩

theorem Refuses.inactive (a : Refuses C K R i S) : ∃ x ∈ R, x ≠ i ∧ x ∉ S := by
  obtain ⟨x,v,w⟩ := a.1.2.2.2
  exact ⟨_,v.1,v.2,w⟩

variable [Finite I]

theorem rare_iff :
    ¬ Abundant C i ↔ (affirmative C i).ncard < (negative C i).ncard := by
  have v : negative C i = C \ affirmative C i := Set.ext fun _ =>
    ⟨fun t => ⟨t.1,fun w => t.2 w.2⟩,fun t => ⟨t.1,fun w => t.2 ⟨t.1,w⟩⟩⟩
  rw [v]
  have q : affirmative C i ⊆ C := fun _ t => t.1
  have p := Set.ncard_sdiff_add_ncard_of_subset q
  change ¬ C.ncard ≤ 2 * (affirmative C i).ncard ↔ _
  omega

/-- Each constant negative trace injects into a constant affirmative trace,
preserving every exterior answer. -/
theorem rare_mixed (u : UnionClosed C) (k : K ∈ C) (p : i ∈ K)
    (h : ¬ Abundant C i) : ¬ Abundant (mixed C K K) i := by
  let A := negative C i \ negative (mixed C K K) i
  let B := affirmative C i \ affirmative (mixed C K K) i
  have blank (S) (t : S ∈ A) : S ∩ K ⊆ ∅ := by
    intro x q
    exact t.2 ⟨⟨t.1.1,Set.inter_subset_right,⟨x,q⟩,⟨i,p,t.1.2⟩⟩,t.1.2⟩
  have bound : A.ncard ≤ B.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun S => S ∪ K) ?_ ?_
    · intro S t
      refine ⟨⟨u _ t.1.1 _ k,Or.inr p⟩,fun v => ?_⟩
      obtain ⟨j,m,n⟩ := v.1.2.2.2
      exact n (Or.inr m)
    intro S s T t e
    exact (Set.union_sdiff_cancel_right (blank _ s)).symm.trans
      ((congrArg (fun V => V \ K) e).trans (Set.union_sdiff_cancel_right (blank _ t)))
  have a : affirmative (mixed C K K) i ⊆ affirmative C i := fun _ w => ⟨w.1.1,w.2⟩
  have b : negative (mixed C K K) i ⊆ negative C i := fun _ w => ⟨w.1.1,w.2⟩
  have c := Set.ncard_sdiff_add_ncard_of_subset a
  have d := Set.ncard_sdiff_add_ncard_of_subset b
  rw [rare_iff] at h ⊢
  unfold A B at bound
  omega

/-- Simultaneous shortfall is visible on a pair. -/
theorem rare_pair (a : ¬ Abundant C i) (b : ¬ Abundant C z) :
    (affirmative C i ∩ affirmative C z).ncard <
      (negative C i ∩ negative C z).ncard := by
  have e : negative C i ∩ negative C z = C \ (affirmative C i ∪ affirmative C z) := by
    refine Set.ext fun S => ⟨fun r => ?_,fun t => ?_⟩
    · exact ⟨r.1.1,fun v => v.elim (fun j => r.1.2 j.2) (fun j => r.2.2 j.2)⟩
    exact ⟨⟨t.1,fun v => t.2 (Or.inl ⟨t.1,v⟩)⟩,⟨t.1,fun v => t.2 (Or.inr ⟨t.1,v⟩)⟩⟩
  rw [e]
  have v : affirmative C i ∪ affirmative C z ⊆ C :=
    fun _ t => t.elim (fun x => x.1) (fun x => x.1)
  have k := Set.ncard_sdiff_add_ncard_of_subset v
  have l := Set.ncard_union_add_ncard_inter (affirmative C i) (affirmative C z)
  change ¬ C.ncard ≤ 2 * (affirmative C i).ncard at a
  change ¬ C.ncard ≤ 2 * (affirmative C z).ncard at b
  omega

/-- Delete z by fixing its answer to no and keeping nonconstant traces.
The two-negative class survives. Inserting z on a surviving affirmative
row injects it into the two-affirmative class. -/
theorem peel (l : R ⊆ K) (p : z ∈ R)
    (h : ∀ j ∈ R, ¬ Abundant (mixed C K R) j)
    (g : ∀ S ∈ mixed C K (R \ {z}), insert z S ∈ C) :
    ∀ j ∈ R \ {z}, ¬ Abundant (mixed C K (R \ {z})) j := by
  intro j m
  let F := mixed C K R
  let H := mixed C K (R \ {z})
  have lo : negative F j ∩ negative F z ⊆ negative H j := by
    rintro S ⟨⟨⟨s,a,⟨y,v,w⟩,_⟩,q⟩,b⟩
    have f : S ∩ K ⊆ R \ {z} :=
      fun i d => ⟨a d,fun e => b.2 ((show i = z from e) ▸ d.1)⟩
    exact ⟨⟨s,f,⟨y,v,f ⟨v,l w⟩⟩,⟨j,m,q⟩⟩,q⟩
  have hi : (affirmative H j).ncard ≤ (affirmative F j ∩ affirmative F z).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun S => insert z S) ?_ ?_
    · rintro S ⟨s,v⟩
      have t : insert z S ∈ F := by
        obtain ⟨x,q,r⟩ := s.2.2.2
        refine ⟨g S s,?_,⟨z,Or.inl rfl,p⟩,⟨x,q.1,fun w => w.elim q.2 r⟩⟩
        rintro y ⟨(rfl|b),a⟩
        · exact p
        exact (s.2.1 ⟨b,a⟩).1
      exact ⟨⟨t,Or.inr v⟩,⟨t,Or.inl rfl⟩⟩
    have n (S) (s : S ∈ affirmative H j) : z ∉ S := fun v => (s.1.2.1 ⟨v,l p⟩).2 rfl
    intro S s T t e
    exact (Set.insert_sdiff_self_of_notMem (n _ s)).symm.trans
      ((congrArg (fun V => V \ {z}) e).trans (Set.insert_sdiff_self_of_notMem (n _ t)))
  exact rare_iff.mpr (lt_of_le_of_lt hi
    ((rare_pair (h _ m.1) (h _ p)).trans_le (Set.ncard_le_ncard lo)))

/-- An inclusion-minimal surviving set of columns has a genuine refusal
at every one of its members, witnessed with all removed columns absent. -/
theorem refusal_core (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (n : ∀ i ∈ K, ¬ Abundant C i) :
    ∃ R ⊆ K, R.Nonempty ∧ (∀ i ∈ R, ¬ Abundant (mixed C K R) i) ∧
      ∀ i ∈ R, ∃ S, Refuses C K R i S := by
  let D := {R | R ⊆ K ∧ R.Nonempty ∧ ∀ i ∈ R, ¬ Abundant (mixed C K R) i}
  have v : K ∈ D := ⟨Set.Subset.rfl,p,fun i q => rare_mixed u k q (n i q)⟩
  obtain ⟨R,⟨l,m,h⟩,r⟩ := (Set.toFinite D).exists_minimal ⟨K,v⟩
  refine ⟨R,l,m,h,fun i q => ?_⟩
  have t : (R \ {i}).Nonempty := by
    have a : 0 < (negative (mixed C K R) i).ncard :=
      lt_of_le_of_lt (Nat.zero_le _) (rare_iff.mp (h _ q))
    obtain ⟨S,⟨_,_,⟨j,b,c⟩,_⟩,z⟩ := (Set.ncard_pos (Set.toFinite _)).mp a
    exact ⟨j,c,fun e => z ((show j = i from e) ▸ b)⟩
  by_contra d
  have g : ∀ S ∈ mixed C K (R \ {i}), insert i S ∈ C :=
    fun S s => by_contra fun w => d ⟨S,s,w⟩
  have v' : R \ {i} ∈ D := ⟨Set.sdiff_subset.trans l,t,peel l q h g⟩
  exact (Set.sdiff_singleton_ssubset.mpr q).2 (r v' Set.sdiff_subset)

/-- A certificate using successive removals, including tables for which
every original cycle has a blocked triple. -/
theorem abundant_of_peeling (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (h : ∀ R ⊆ K, R.Nonempty → ∃ i ∈ R, ∀ S ∈ mixed C K (R \ {i}), insert i S ∈ C) :
    ∃ i ∈ K, Abundant C i := by
  by_contra! n
  obtain ⟨R,l,m,_,r⟩ := refusal_core u k p n
  obtain ⟨i,q,g⟩ := h R l m
  obtain ⟨S,s,v⟩ := r i q
  exact v (g S s)

#print axioms Refuses.missing
#print axioms Refuses.outside
#print axioms Refuses.active
#print axioms Refuses.inactive
#print axioms rare_iff
#print axioms rare_mixed
#print axioms rare_pair
#print axioms peel
#print axioms refusal_core
#print axioms abundant_of_peeling

end GaloisForLFunctions.HTGeometry.Distinctions.Families
