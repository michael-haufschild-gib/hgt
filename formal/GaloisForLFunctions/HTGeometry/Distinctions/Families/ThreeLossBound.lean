import GaloisForLFunctions.HTGeometry.Distinctions.Families.ThreeLoss

/-!
# Opposite intersections in the sharp example

A nonempty front intersection already gives a row. With empty front
there are exactly four possible backs for any two distinct columns.
They have a single common core.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.ThreeLoss

variable {I : Type*} {x y : I} {U V : Set I} {R : Set (I ⊕ I)}

private theorem inter_block (S T U V : Set I) :
    block S U ∩ block T V = block (S ∩ T) (U ∩ V) := by
  refine Set.ext fun z => ?_
  cases z <;> exact Iff.rfl

private theorem blank_left (p : x ∉ U) : {x} ∩ U = ∅ := by
  exact Set.not_nonempty_iff_eq_empty.mp fun ⟨_,rfl,q⟩ => p q

private theorem blank_right (p : x ∉ U) : U ∩ {x} = ∅ := by
  exact Set.not_nonempty_iff_eq_empty.mp fun ⟨_,q,rfl⟩ => p q

private theorem side (s : R ∈ opposite (family I) (Sum.inl x) (Sum.inl y)) :
    (∃ T : Set I, x ∉ T ∧ R = block T Set.univ) ∨ R = block {y} {y}ᶜ := by
  obtain ⟨⟨(⟨T,rfl⟩|⟨a,rfl⟩),n⟩,p⟩ := s
  · have m : T.Nonempty := ⟨y,front_ordinary.mp p⟩
    exact Or.inl ⟨T,fun q => n (front_ordinary.mpr q),if_neg (Set.nonempty_iff_ne_empty.mp m)⟩
  exact Or.inr (congrArg extra (front_extra.mp p).symm)

private def blanks (x y : I) : Set (Set (I ⊕ I)) :=
  {block ∅ Set.univ,block ∅ {y}ᶜ} ∪ {block ∅ {x}ᶜ,block ∅ ({y}ᶜ ∩ {x}ᶜ)}

private theorem dichotomy (p : x ≠ y)
    (r : R ∈ crosses (family I) (Sum.inl x) (Sum.inl y)) :
    R ∈ blanks x y ∨ (R ∈ family I ∧ R.Nonempty) := by
  obtain ⟨_,s,_,t,rfl⟩ := r
  rcases side s with ⟨S,n,rfl⟩|rfl <;> rcases side t with ⟨T,m,rfl⟩|rfl
  · rw [inter_block,Set.univ_inter]
    by_cases e : S ∩ T = ∅
    · rw [e]
      exact Or.inl (Or.inl (Or.inl rfl))
    obtain ⟨i,h⟩ := Set.nonempty_iff_ne_empty.mpr e
    exact Or.inr ⟨Or.inl ⟨_,if_neg e⟩,Sum.inl i,h⟩
  · rw [inter_block,blank_right n,Set.univ_inter]
    exact Or.inl (Or.inr (Or.inl rfl))
  · rw [inter_block,blank_left m,Set.inter_univ]
    exact Or.inl (Or.inl (Or.inr rfl))
  rw [inter_block,blank_left (show y ∉ ({x} : Set I) from Ne.symm p)]
  exact Or.inl (Or.inr (Or.inr rfl))

private theorem single_row (p : x ≠ y) (m : U = Set.univ ∨ U = {y}ᶜ) :
    block {y} U ∈ opposite (family I) (Sum.inl x) (Sum.inl y) := by
  refine ⟨⟨?_,p⟩,rfl⟩
  rcases m with rfl|rfl
  · exact Or.inl ⟨{y},if_neg (Set.nonempty_iff_ne_empty.mp (show ({y} : Set I).Nonempty from ⟨y,rfl⟩))⟩
  exact Or.inr ⟨y,rfl⟩

private theorem blank_subset (p : x ≠ y) :
    blanks x y ⊆ crosses (family I) (Sum.inl x) (Sum.inl y) := by
  have b (U V : Set I) (m : U = Set.univ ∨ U = {y}ᶜ) (n : V = Set.univ ∨ V = {x}ᶜ) :
      block ∅ (U ∩ V) ∈ crosses (family I) (Sum.inl x) (Sum.inl y) := by
    refine ⟨_,single_row p m,_,single_row (Ne.symm p) n,?_⟩
    rw [inter_block,blank_left (show y ∉ ({x} : Set I) from Ne.symm p)]
  rintro _ ((rfl|rfl)|(rfl|rfl))
  · simpa only [Set.univ_inter] using b _ _ (Or.inl rfl) (Or.inl rfl)
  · simpa only [Set.inter_univ] using b _ _ (Or.inr rfl) (Or.inl rfl)
  · simpa only [Set.univ_inter] using b _ _ (Or.inl rfl) (Or.inr rfl)
  exact b _ _ (Or.inr rfl) (Or.inr rfl)

private theorem blank_core (r : R ∈ blanks x y) : core (family I) R = ∅ := by
  have n (i : I) : Sum.inl i ∉ R := by
    rcases r with ((rfl|rfl)|(rfl|rfl)) <;> exact Set.notMem_empty i
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨z,q⟩
  obtain ⟨S,s,m,l⟩ := core_at.mp q
  obtain ⟨_,⟨i,rfl⟩,t⟩ := hits I S s ⟨z,m⟩
  exact n i (l t)

variable [Finite I]

private theorem blank_count (p : x ≠ y) : (blanks x y).ncard = 4 := by
  have a : block ∅ Set.univ ≠ block ∅ ({y}ᶜ : Set I) := fun e =>
    (show y ≠ y from (Set.ext_iff.mp e (Sum.inr y)).mp (Set.mem_univ y)) rfl
  have b : block ∅ {x}ᶜ ≠ block ∅ ({y}ᶜ ∩ {x}ᶜ : Set I) := fun e =>
    (show y ∈ ({y}ᶜ ∩ {x}ᶜ : Set I) from
      (Set.ext_iff.mp e (Sum.inr y)).mp (Ne.symm p)).1 rfl
  have d : Disjoint ({block ∅ Set.univ,block ∅ {y}ᶜ} : Set (Set (I ⊕ I)))
      {block ∅ {x}ᶜ,block ∅ ({y}ᶜ ∩ {x}ᶜ)} := by
    refine Set.disjoint_left.mpr fun R r q => ?_
    have v : Sum.inr x ∈ R := by
      rcases r with rfl|rfl
      · exact Set.mem_univ x
      exact p
    rcases q with rfl|rfl
    · exact (show x ≠ x from v) rfl
    exact (show x ∈ ({y}ᶜ ∩ {x}ᶜ : Set I) from v).2 rfl
  rw [blanks,Set.ncard_union_eq d,Set.ncard_pair a,Set.ncard_pair b]

/-- The only nontrivial fibre of the core map consists of all four
empty-front intersections. -/
theorem loss (p : x ≠ y) : meetLoss (family I) (Sum.inl x) (Sum.inl y) = 3 := by
  let E := crosses (family I) (Sum.inl x) (Sum.inl y)
  let Q := blanks x y
  have l : Q ⊆ E := blank_subset p
  have f (S) (s : S ∈ E \ Q) : core (family I) S = S ∧ S.Nonempty := by
    obtain ⟨r,t⟩ := (dichotomy p s.1).resolve_left s.2
    exact ⟨core_eq r,t⟩
  have a : core (family I) '' E = (E \ Q) ∪ {∅} := by
    refine Set.ext fun R => ⟨?_,?_⟩
    · rintro ⟨S,s,rfl⟩
      by_cases q : S ∈ Q
      · exact Or.inr (blank_core q)
      exact Or.inl ((f S ⟨s,q⟩).1.symm ▸ (show S ∈ E \ Q from ⟨s,q⟩))
    rintro (s|rfl)
    · exact ⟨R,s.1,(f R s).1⟩
    have q : block ∅ Set.univ ∈ Q := Or.inl (Or.inl rfl)
    exact ⟨_,l q,blank_core q⟩
  have d : Disjoint (E \ Q) {∅} :=
    Set.disjoint_left.mpr fun S s t => Set.nonempty_iff_ne_empty.mp (f S s).2 t
  have m := Set.ncard_sdiff_add_ncard_of_subset l
  have b : Q.ncard = 4 := blank_count p
  change E.ncard - (core (family I) '' E).ncard = 3
  rw [a,Set.ncard_union_eq d,Set.ncard_singleton]
  omega

/-- An explicit union family of every finite rank. The front is minimal
and its distinct pairs have loss three. Above rank two all front columns
are rare, whereas all back columns are abundant. -/
theorem sharp (I : Type*) [Finite I] :
    UnionClosed (family I) ∧ ∅ ∈ family I ∧
      Hits (family I) (front I) ∧ Irredundant (family I) (front I) ∧
      (∀ x ∈ front I, ∀ y ∈ front I, x ≠ y → meetLoss (family I) x y = 3) ∧
      (Nat.card I ≤ 2 ∨ ((∀ x ∈ front I, ¬ Abundant (family I) x) ∧
        ∀ i : I, Abundant (family I) (Sum.inr i))) := by
  refine ⟨closed I,empty_row I,hits I,irredundant I,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ p
    exact loss (fun e => p (congrArg Sum.inl e))
  refine or_iff_not_imp_left.mpr fun h => ⟨?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    have e := front_count x
    unfold Abundant
    omega
  intro i
  have a := back_count i
  have b := size I
  have r : 0 < 2 ^ Nat.card I := Nat.pow_pos (by decide)
  unfold Abundant
  omega

#print axioms loss
#print axioms sharp

end GaloisForLFunctions.HTGeometry.Distinctions.Families.ThreeLoss
