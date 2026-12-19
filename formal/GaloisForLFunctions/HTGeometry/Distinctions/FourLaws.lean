import GaloisForLFunctions.HTGeometry.Distinctions.AnonymousInputs

/-!
# The four anonymous laws of finite arity

Under arbitrary permutations of a finite family of first inputs,
one may keep the entire record, identify antipodal records, read
parity, or forget the record. In low arity some choices coincide.
Among nonconstant laws with minimal output only parity remains.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

variable {I : Type u} {K : Set (Set I)} {S : Set I}

def Singles (K : Set (Set I)) := ∀ i, {i} ∈ K

theorem Linear.of_finite (l : Linear K) (m : Singles K) (s : S.Finite) : S ∈ K := by
  induction S, s using Set.Finite.induction_on with
  | empty => exact l.1
  | @insert i T h _ ih =>
    rw [insert_toggle h]
    exact l.2 (m i) ih

theorem no_singles (w : Invariant K) (k : ¬Singles K) (i : I) : {i} ∉ K :=
  fun h => k fun j => (w.singleton i j).mp h

theorem finite_part (l : Linear K) (w : Invariant K) (k : ¬Singles K) (m : Interior K)
    (s : S.Finite) :
    (S ∈ K ↔ Even S.ncard) ∧ ∀ i, toggle {i} S ∈ K ↔ ¬Even S.ncard := by
  induction S, s using Set.Finite.induction_on with
  | empty =>
    rw [Set.ncard_empty]
    have e : Even (0 : ℕ) := ⟨0,rfl⟩
    refine ⟨iff_of_true l.1 e,fun i => ?_⟩
    rw [toggle_zero]; exact iff_of_false (no_singles w k i) (not_not.mpr e)
  | @insert x T n t ih =>
    rw [Set.ncard_insert_of_notMem n t,Nat.even_add_one,insert_toggle n]
    refine ⟨ih.2 x,fun i => ?_⟩
    rw [← toggle_assoc,l.shift (two_singletons l w m i x),not_not]
    exact ih.1

def evenFinite (I : Type u) := {S : Set I | S.Finite ∧ Even S.ncard}

theorem evenLinear (I : Type u) : Linear (evenFinite I) := by
  refine ⟨⟨Set.finite_empty,by rw [Set.ncard_empty]; exact ⟨0,rfl⟩⟩,?_⟩
  rintro S T ⟨s,i⟩ ⟨t,j⟩
  exact ⟨toggle_finite s t,(toggle_even s t).mpr (iff_of_true i j)⟩

theorem finite_preimage (e : Equiv.Perm I) (S : Set I) :
    (e ⁻¹' S).Finite ↔ S.Finite :=
  ⟨fun h => Set.image_preimage_eq S e.surjective ▸ h.image e,
    fun h => h.preimage e.injective.injOn⟩

theorem count_preimage (e : Equiv.Perm I) (S : Set I) :
    (e ⁻¹' S).ncard = S.ncard :=
  (Set.ncard_image_of_injective _ e.injective).symm.trans
    (congrArg Set.ncard (Set.image_preimage_eq _ e.surjective))

theorem evenInvariant (I : Type u) : Invariant (evenFinite I) := by
  intro e S
  simp only [evenFinite,Set.mem_setOf_eq,finite_preimage,count_preimage]

theorem zero_law (I : Type u) : Linear ({∅} : Set (Set I)) ∧ Invariant ({∅} : Set (Set I)) := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro S T a b
    rw [Set.mem_singleton_iff] at a b
    rw [a,b,toggle_zero]; exact rfl
  intro e S
  rw [Set.mem_singleton_iff,Set.mem_singleton_iff,e.preimage_eq_iff_eq_image,Set.image_empty]

theorem antipode_law (I : Type u) :
    Linear ({∅,Set.univ} : Set (Set I)) ∧ Invariant ({∅,Set.univ} : Set (Set I)) := by
  refine ⟨⟨.inl rfl,?_⟩,?_⟩
  · intro S T a b
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a b ⊢
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
      simp only [zero_toggle,toggle_zero,toggle_same,true_or,or_true]
  intro e S
  rw [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_insert_iff,Set.mem_singleton_iff,
    e.preimage_eq_iff_eq_image,e.preimage_eq_iff_eq_image,Set.image_empty,Set.image_univ,
    e.surjective.range_eq]

theorem total_law (I : Type u) : Linear (Set.univ : Set (Set I)) ∧
    Invariant (Set.univ : Set (Set I)) :=
  ⟨⟨Set.mem_univ _,fun _ _ _ _ => Set.mem_univ _⟩,fun _ _ => Iff.rfl⟩

theorem four_laws [Finite I] :
    Linear K ∧ Invariant K ↔
      K = {∅} ∨ K = {∅,Set.univ} ∨ K = evenFinite I ∨ K = Set.univ := by
  constructor
  · rintro ⟨l,w⟩
    by_cases k : Interior K
    · by_cases m : Singles K
      · exact .inr (.inr (.inr (Set.eq_univ_of_forall fun _ => l.of_finite m (Set.toFinite _))))
      right; right; left
      ext S
      exact (finite_part l w m k (Set.toFinite S)).1.trans
        (and_iff_right (Set.toFinite S)).symm
    exact (no_interior l k).imp_right Or.inl
  rintro (rfl|rfl|rfl|rfl)
  · exact zero_law _
  · exact antipode_law _
  · exact ⟨evenLinear _,evenInvariant _⟩
  exact total_law _

def Visible {B : Set I} (F : Operation B) : Prop :=
  ∃ (X : Type u) (a : Family B X) (x y : X), ¬(F X a) x y

theorem visible_iff {B : Set I} {F : Operation B} (h : Natural F) :
    Visible F ↔ kernel F ≠ Set.univ := by
  constructor
  · rintro ⟨X,a,x,y,n⟩ k
    exact n ((h.formula a x y).mpr (by rw [k]; exact Set.mem_univ _))
  intro k
  obtain ⟨S,w⟩ := Set.nonempty_compl.mpr k
  exact ⟨_,test B S,⟨false⟩,⟨true⟩,w⟩

theorem only_parity [Finite I] {F : Operation (Set.univ : Set I)}
    (h : Natural F) (a : Anonymous F) (s : Small F) (v : Visible F) :
    kernel F = evenFinite I := by
  have k := ((small_iff h).mp s).1.finite
  rcases ((anonymous_iff h).mp a).focus with e|e
  · apply False.elim
    apply (visible_iff h).mp v
    rw [k,e]
    apply Set.eq_univ_of_forall
    intro S
    change Even (∅ ∩ S).ncard
    rw [Set.empty_inter,Set.ncard_empty]; exact ⟨0,rfl⟩
  rw [k,e]
  ext S
  rw [parity,evenFinite,Set.mem_setOf_eq,Set.mem_setOf_eq,Set.univ_inter,and_iff_right
    (Set.toFinite S)]

theorem parity_decision [Finite I] {F : Operation (Set.univ : Set I)}
    (h : Natural F) (a : Anonymous F) (s : Small F) (v : Visible F)
    {X : Type u} (A : Family Set.univ X) (x y : X) :
    (F X A) x y ↔ Even (diff A x y).ncard := by
  rw [h.formula,only_parity h a s v]
  exact and_iff_right (Set.toFinite _)

/-- Existence and uniqueness for every nonempty finite index set. -/
theorem unique_parity (I : Type u) [Finite I] [Nonempty I] :
    ∃! F : Operation (Set.univ : Set I), Natural F ∧ Anonymous F ∧ Small F ∧ Visible F := by
  let k := parity_valid (Set.toFinite (Set.univ : Set I)) (Set.Subset.rfl)
  have e : kernel k.law = evenFinite I := by
    rw [k.exact_kernel]
    ext S
    rw [parity,evenFinite,Set.mem_setOf_eq,Set.mem_setOf_eq,Set.univ_inter,
      and_iff_right (Set.toFinite S)]
  have a : Anonymous k.law := (anonymous_iff k.natural).mpr (by rw [e]; exact evenInvariant _)
  have v : Visible k.law := by
    apply (visible_iff k.natural).mpr
    obtain ⟨i⟩ := ‹Nonempty I›
    intro w
    have t : {i} ∈ evenFinite I := by rw [← e,w]; exact Set.mem_univ _
    have b := t.2
    rw [Set.ncard_singleton,Nat.even_iff] at b
    exact (by decide : ¬1 % 2 = 0) b
  exact ⟨k.law,⟨k.natural,a,parity_small (Set.toFinite _) Set.Subset.rfl,v⟩,
    fun _ t => Natural.ext t.1 k.natural
      ((only_parity t.1 t.2.1 t.2.2.1 t.2.2.2).trans e.symm)⟩

#print axioms unique_parity
#print axioms finite_part
#print axioms evenLinear
#print axioms evenInvariant
#print axioms four_laws
#print axioms visible_iff
#print axioms only_parity
#print axioms parity_decision

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
