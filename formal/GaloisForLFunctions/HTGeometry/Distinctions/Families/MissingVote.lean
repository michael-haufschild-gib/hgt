import GaloisForLFunctions.HTGeometry.Distinctions.Families.AtomicReports

/-!
# Near-half columns and the image of adjoining a row

If one more vote would make x abundant, every column varying on the
x-negative rows must also be absent somewhere among the x-positive
rows. If two more votes suffice, a column present at every x-positive
row can have only one further vote.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C : Set (Set I)} {K R S T : Set I} {x y z : I}

def adjoined (C : Set (Set I)) (x y : I) (K : Set I) :=
  (fun S => S ∪ K) '' opposite C x y

theorem adjoined_rows (u : UnionClosed C) (k : K ∈ C) (v : x ∈ K) (y : I) :
    adjoined C x y K ⊆ bothYes C x y := by
  rintro _ ⟨S,s,rfl⟩
  exact ⟨⟨u _ s.1.1 _ k,Or.inr v⟩,Or.inl s.2⟩

theorem in_adjoined (a : R ∈ adjoined C x y K) : K ⊆ R := by
  obtain ⟨_,_,rfl⟩ := a
  exact Set.subset_union_right

theorem atom_not_adjoined (k : K ∈ atoms C) (v : x ∈ K) (y : I) :
    K ∉ adjoined C x y K := by
  rintro ⟨S,s,e⟩
  change S ∪ K = K at e
  have l : S ⊆ K := e ▸ Set.subset_union_left
  exact s.1.2 (k.2.2 S s.1.1 ⟨y,s.2⟩ l v)

variable [Finite I]

theorem varying_entry (l : (adjoined C x y K).ncard < (opposite C x y).ncard) :
    ∃ z ∈ K, (∃ S ∈ opposite C x y, z ∈ S) ∧ ∃ T ∈ opposite C x y, z ∉ T := by
  by_contra h
  have g (z) (p : z ∈ K) (S) (s : S ∈ opposite C x y) (b : z ∈ S)
      (T) (t : T ∈ opposite C x y) : z ∈ T :=
    by_contra fun q => h ⟨z,p,⟨S,s,b⟩,T,t,q⟩
  have j : Set.InjOn (fun S => S ∪ K) (opposite C x y) := by
    intro S s T t e
    change S ∪ K = T ∪ K at e
    refine Set.ext fun z => ⟨fun v => ?_,fun v => ?_⟩
    · exact ((Set.ext_iff.mp e z).mp (Or.inl v)).elim id fun q => g z q S s v T t
    exact ((Set.ext_iff.mp e z).mpr (Or.inl v)).elim id fun q => g z q T t v S s
  exact l.not_ge (Set.ncard_le_ncard_of_injOn (fun S => S ∪ K)
    (fun S s => ⟨S,s,rfl⟩) j)

theorem missing_vote (n : ¬ Abundant C z) (m : C.ncard ≤ 2 * frequency C x + 2)
    (s : S ∈ C) (v : z ∈ S) (w : x ∉ S) : ∃ T ∈ affirmative C x, z ∉ T := by
  by_contra h
  have l : affirmative C x ⊂ affirmative C z :=
    ⟨fun T t => ⟨t.1,by_contra fun q => h ⟨T,t,q⟩⟩,fun r => w (r ⟨s,v⟩).2⟩
  have a : frequency C x < frequency C z := Set.ncard_lt_ncard l
  exact n (show C.ncard ≤ 2 * frequency C z by omega)

theorem single_extra_vote (n : ¬ Abundant C z) (m : C.ncard ≤ 2 * frequency C x + 4)
    (l : affirmative C x ⊆ affirmative C z)
    (s : S ∈ negative C x) (t : T ∈ negative C x) (v : z ∈ S) (w : z ∈ T) : S = T := by
  by_contra q
  have d : Disjoint (affirmative C x) {S,T} := by
    refine Set.disjoint_left.mpr fun _ r h => ?_
    rcases h with rfl|rfl
    · exact s.2 r.2
    exact t.2 r.2
  have b : affirmative C x ∪ {S,T} ⊆ affirmative C z := by
    rintro _ (h|rfl|rfl)
    · exact l h
    · exact ⟨s.1,v⟩
    exact ⟨t.1,w⟩
  have a := Set.ncard_le_ncard b
  rw [Set.ncard_union_eq d,Set.ncard_pair q] at a
  change frequency C x + 2 ≤ frequency C z at a
  exact n (show C.ncard ≤ 2 * frequency C z by omega)

/-- If the 11 rows all contain K, the 01 rows meeting K must be the
largest 01 row. Deleting that one row restores injectivity. -/
theorem full_image_loss (u : UnionClosed C) (n : ∀ i, ¬ Abundant C i)
    (k : K ∈ C) (w : y ∉ K)
    (mx : C.ncard ≤ 2 * frequency C x + 4) (my : C.ncard ≤ 2 * frequency C y + 2)
    (g : ∀ U ∈ bothYes C x y, K ⊆ U) : unionLoss C x y K ≤ 1 := by
  by_contra h
  change ¬ (opposite C x y).ncard - (adjoined C x y K).ncard ≤ 1 at h
  have top (z : I) (b : z ∈ K) (S) (s : S ∈ opposite C x y) (v : z ∈ S)
      (T) (t : T ∈ opposite C x y) : T ⊆ S := by
    obtain ⟨U,r,q⟩ := missing_vote (n z) my k b w
    have l : affirmative C x ⊆ affirmative C z := by
      intro A a
      have p : A ∪ U ∈ bothYes C x y := ⟨⟨u _ a.1 _ r.1,Or.inl a.2⟩,Or.inr r.2⟩
      exact ⟨a.1,(g _ p b).resolve_right q⟩
    have a : S ∪ T ∈ negative C x := ⟨u _ s.1.1 _ t.1.1,fun p => p.elim s.1.2 t.1.2⟩
    have e := single_extra_vote (n z) mx l a s.1 (Or.inl v) v
    exact Set.subset_union_right.trans e.le
  obtain ⟨z,b,⟨S,s,v⟩,_⟩ := varying_entry
    (show (adjoined C x y K).ncard < (opposite C x y).ncard by omega)
  have d (T) (t : T ∈ opposite C x y \ {S}) : T ∩ K ⊆ ∅ := by
    intro i p
    exact (t.2 (Set.Subset.antisymm (top z b S s v T t.1)
      (top i p.2 T t.1 p.1 S s))).elim
  have a : (opposite C x y \ {S}).ncard ≤ (adjoined C x y K).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun T => T ∪ K) (fun T t => ⟨T,t.1,rfl⟩) ?_
    intro T t U r f
    exact (Set.union_sdiff_cancel_right (d _ t)).symm.trans
      ((congrArg (fun V => V \ K) f).trans (Set.union_sdiff_cancel_right (d _ r)))
  rw [Set.ncard_sdiff_singleton_of_mem s] at a
  omega

#print axioms adjoined_rows
#print axioms in_adjoined
#print axioms atom_not_adjoined
#print axioms varying_entry
#print axioms missing_vote
#print axioms single_extra_vote
#print axioms full_image_loss

end GaloisForLFunctions.HTGeometry.Distinctions.Families
