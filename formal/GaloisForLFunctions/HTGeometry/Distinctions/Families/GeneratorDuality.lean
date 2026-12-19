import GaloisForLFunctions.HTGeometry.Distinctions.Families.Peeling

/-!
# Recovering a union from the generators that do not fit

Transposing a rectangular incidence table exchanges two union-closed
families. The operation reversing the order lists which generators fail
to fit in the observed union. Every negative answer at a column becomes
an affirmative answer simultaneously on a whole row of the transpose.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I J : Type*} {G : I → Set J} {i : I} {j : J} {S T : Set J}

/-- Arbitrary unions of generators, including the empty union. -/
def generated (G : I → Set J) : Set (Set J) :=
  {S | ∀ j ∈ S, ∃ i, j ∈ G i ∧ G i ⊆ S}

def transpose (G : I → Set J) (j : J) := {i | j ∈ G i}

def denied (G : I → Set J) (S : Set J) := {i | ¬ G i ⊆ S}

def containing (C : Set (Set J)) (A : Set J) := {S ∈ C | A ⊆ S}

theorem generator (G : I → Set J) (i : I) : G i ∈ generated G :=
  fun _ p => ⟨i,p,Set.Subset.rfl⟩

theorem empty_generated (G : I → Set J) : ∅ ∈ generated G :=
  fun j p => (Set.notMem_empty j p).elim

theorem generated_closed (G : I → Set J) : UnionClosed (generated G) := by
  rintro S s T t j (p|p)
  · obtain ⟨i,b,q⟩ := s j p
    exact ⟨i,b,q.trans Set.subset_union_left⟩
  obtain ⟨i,b,q⟩ := t j p
  exact ⟨i,b,q.trans Set.subset_union_right⟩

theorem denied_antitone (G : I → Set J) : Antitone (denied G) :=
  fun _ _ l _ p q => p (q.trans l)


theorem denied_of_missing (G : I → Set J) (p : j ∉ S) :
    transpose G j ⊆ denied G S :=
  fun _ b q => p (q b)

theorem denied_generated (G : I → Set J) (S : Set J) :
    denied G S ∈ generated (transpose G) := by
  intro i p
  obtain ⟨x,m,n⟩ := Set.not_subset.mp p
  exact ⟨x,m,denied_of_missing G n⟩

/-- Applying denial twice recovers exactly the union of generators fitting
inside the given set. -/
theorem recover_at (G : I → Set J) (S : Set J) (j : J) :
    j ∈ denied (transpose G) (denied G S) ↔ ∃ i, j ∈ G i ∧ G i ⊆ S := by
  constructor
  · intro p
    obtain ⟨i,m,n⟩ := Set.not_subset.mp p
    exact ⟨i,m,by_contra n⟩
  rintro ⟨i,m,l⟩ p
  exact p (show i ∈ transpose G j from m) l

theorem recovered (s : S ∈ generated G) :
    denied (transpose G) (denied G S) = S := by
  refine Set.ext fun j => (recover_at G S j).trans ⟨?_,s j⟩
  rintro ⟨_,p,q⟩
  exact q p

theorem denied_injective (G : I → Set J) : Set.InjOn (denied G) (generated G) :=
  fun _ s _ t e => (recovered s).symm.trans
    ((congrArg (denied (transpose G)) e).trans (recovered t))

theorem denied_onto (G : I → Set J) (j : J) :
    denied G '' negative (generated G) j =
      containing (generated (transpose G)) (transpose G j) := by
  refine Set.ext fun R => ⟨?_,fun r => ?_⟩
  · rintro ⟨S,s,rfl⟩
    exact ⟨denied_generated G S,denied_of_missing G s.2⟩
  exact ⟨denied (transpose G) R,⟨denied_generated _ _,fun z => z r.2⟩,recovered r.1⟩

theorem dual_card (G : I → Set J) :
    (generated G).ncard = (generated (transpose G)).ncard := by
  refine Set.ncard_congr (fun S _ => denied G S) (fun S _ => denied_generated _ S)
    (fun _ _ s t e => denied_injective G s t e) ?_
  exact fun T t => ⟨_,denied_generated (transpose G) T,recovered t⟩

theorem frequency_add_negative [Finite J] (C : Set (Set J)) (j : J) :
    frequency C j + (negative C j).ncard = C.ncard := by
  have eq : affirmative C j ∪ negative C j = C := Set.ext fun S =>
    ⟨fun s => s.elim (fun a => a.1) (fun a => a.1),
     fun s => (em (j ∈ S)).elim (fun p => Or.inl ⟨s,p⟩) (fun p => Or.inr ⟨s,p⟩)⟩
  have d : Disjoint (affirmative C j) (negative C j) :=
    Set.disjoint_left.mpr fun _ a b => b.2 a.2
  exact (Set.ncard_union_eq d).symm.trans (congrArg Set.ncard eq)

/-- The exact dual count. Only the columns, not the list of generators,
need to be finite. -/
theorem dual_frequency [Finite J] (G : I → Set J) (j : J) :
    frequency (generated G) j +
      (containing (generated (transpose G)) (transpose G j)).ncard = (generated G).ncard := by
  have p : Set.InjOn (denied G) (negative (generated G) j) :=
    fun _ s _ t e => denied_injective G s.1 t.1 e
  rw [← denied_onto,Set.InjOn.ncard_image p]
  exact frequency_add_negative _ _

/-- At every incidence, one of the two opposed frequencies is at least half. -/
theorem dual_edge [Finite I] [Finite J] (p : j ∈ G i) :
    Abundant (generated G) j ∨ Abundant (generated (transpose G)) i := by
  have l : containing (generated (transpose G)) (transpose G j) ⊆
      affirmative (generated (transpose G)) i := fun _ s => ⟨s.1,s.2 p⟩
  have b : (containing (generated (transpose G)) (transpose G j)).ncard ≤
      frequency (generated (transpose G)) i := Set.ncard_le_ncard l
  have a := dual_frequency G j
  have c := dual_card G
  unfold Abundant
  omega

#print axioms generator
#print axioms empty_generated
#print axioms generated_closed
#print axioms denied_antitone
#print axioms denied_of_missing
#print axioms denied_generated
#print axioms recover_at
#print axioms recovered
#print axioms denied_injective
#print axioms denied_onto
#print axioms dual_card
#print axioms frequency_add_negative
#print axioms dual_frequency
#print axioms dual_edge

end GaloisForLFunctions.HTGeometry.Distinctions.Families
