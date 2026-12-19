import GaloisForLFunctions.HTGeometry.Distinctions.Families.MissingVote

/-!
# Maximal negative rows

The union of the rows missing a column determines its entire occurrence
profile. A staircase count at each of two positions bounds how many
different profiles can be outside the 11 cell.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C : Set (Set I)} {H S : Set I} {x y : I} {M : ℕ}

def lastNo (C : Set (Set I)) (x : I) := core C {x}ᶜ

def profiles (C : Set (Set I)) (H : Set I) := lastNo C '' H

def residual (C : Set (Set I)) (H : Set I) (x y : I) :=
  bothYes C x y \ profiles C H

theorem lastNo_absent (C : Set (Set I)) (x : I) : x ∉ lastNo C x :=
  fun p => (core_subset C {x}ᶜ p) rfl

theorem below_lastNo (s : S ∈ C) : S ⊆ lastNo C x ↔ x ∉ S :=
  ⟨fun l p => lastNo_absent C x (l p),fun n _ p => core_at.mpr
    ⟨S,s,p,fun i q r => n ((show i = x from r) ▸ q)⟩⟩

theorem no_profile_above (l : H ⊆ S) : S ∉ profiles C H := by
  rintro ⟨x,p,rfl⟩
  exact lastNo_absent C x (l p)

theorem missing_lastNo (p : x ∉ lastNo C y) : affirmative C x ⊆ affirmative C y :=
  fun _ s => ⟨s.1,by_contra fun q => p ((below_lastNo s.1).mpr q s.2)⟩

variable [Finite I]

theorem lastNo_row (u : UnionClosed C) (e : ∅ ∈ C) (x : I) : lastNo C x ∈ C :=
  core_mem u e _

theorem lastNo_eq_iff (u : UnionClosed C) (e : ∅ ∈ C) :
    lastNo C x = lastNo C y ↔ affirmative C x = affirmative C y := by
  refine ⟨fun h => Set.Subset.antisymm (missing_lastNo ?_) (missing_lastNo ?_),
    fun h => Set.Subset.antisymm ?_ ?_⟩
  · rw [← h]
    exact lastNo_absent C x
  · rw [h]
    exact lastNo_absent C y
  · exact (below_lastNo (lastNo_row u e x)).mpr fun q =>
      lastNo_absent C x (h.ge ⟨lastNo_row u e x,q⟩).2
  exact (below_lastNo (lastNo_row u e y)).mpr fun q =>
    lastNo_absent C y (h.le ⟨lastNo_row u e y,q⟩).2

/-- Among the profiles missing x, choose the most frequent column t.
All remaining profiles add a vote for t outside the votes for x. -/
theorem staircase (u : UnionClosed C) (e : ∅ ∈ C) (h : ∀ t ∈ H, frequency C t ≤ M)
    (p : x ∈ H) :
    ({S ∈ profiles C H | x ∉ S}).ncard + frequency C x ≤ M + 1 := by
  let A := {t ∈ H | x ∉ lastNo C t}
  obtain ⟨t,⟨q,n⟩,m⟩ := Set.exists_max_image A (frequency C) (Set.toFinite _)
    ⟨x,p,lastNo_absent C x⟩
  have l : affirmative C x ⊆ affirmative C t := missing_lastNo n
  have v : {S ∈ profiles C H | x ∉ S} ⊆
      insert (lastNo C t) (affirmative C t \ affirmative C x) := by
    rintro _ ⟨⟨z,b,rfl⟩,w⟩
    by_cases j : t ∈ lastNo C z
    · exact Or.inr ⟨⟨lastNo_row u e z,j⟩,fun a => w a.2⟩
    have a := Set.eq_of_subset_of_ncard_le (missing_lastNo j) (m z ⟨b,w⟩)
    exact Or.inl ((lastNo_eq_iff u e).mpr a.symm)
  have a := (Set.ncard_le_ncard v).trans (Set.ncard_insert_le _ _)
  have b := Set.ncard_sdiff_add_ncard_of_subset l
  change (affirmative C t \ affirmative C x).ncard + frequency C x = frequency C t at b
  have r := h t q
  omega

theorem cell_balance (C : Set (Set I)) (x y : I) :
    frequency C x + frequency C y + (bothNo C x y).ncard =
      C.ncard + (bothYes C x y).ncard := by
  have a := split_yes C y x
  rw [bothYes_symm] at a
  have b := split_no C x y
  have c := frequency_add_negative C x
  omega

/-- Two staircase estimates leave an explicit count of the 11 rows
that are not maximal negatives. -/
theorem two_column_bound (u : UnionClosed C) (e : ∅ ∈ C)
    (h : ∀ t ∈ H, frequency C t ≤ M) (p : x ∈ H) (q : y ∈ H) :
    (profiles C H).ncard + (residual C H x y).ncard + C.ncard ≤
      (bothNo C x y).ncard + 2 * M + 2 := by
  let A := {S ∈ profiles C H | x ∉ S}
  let B := {S ∈ profiles C H | y ∉ S}
  let E := profiles C H ∩ bothYes C x y
  have l : profiles C H ⊆ (A ∪ B) ∪ E := by
    rintro _ ⟨t,r,rfl⟩
    have s : lastNo C t ∈ profiles C H := ⟨t,r,rfl⟩
    by_cases b : x ∈ lastNo C t
    · by_cases c : y ∈ lastNo C t
      · exact Or.inr ⟨s,⟨lastNo_row u e t,b⟩,c⟩
      exact Or.inl (Or.inr ⟨s,c⟩)
    exact Or.inl (Or.inl ⟨s,b⟩)
  have a := (Set.ncard_le_ncard l).trans (Set.ncard_union_le _ _)
  have b := Set.ncard_union_le A B
  have d : E ∪ residual C H x y ⊆ bothYes C x y :=
    fun _ s => s.elim (fun r => r.2) (fun r => r.1)
  have g := Set.ncard_le_ncard d
  rw [Set.ncard_union_eq (show Disjoint E (residual C H x y) from
    Set.disjoint_left.mpr fun _ r s => s.2 r.1)] at g
  have i : A.ncard + frequency C x ≤ M + 1 := staircase u e h p
  have j : B.ncard + frequency C y ≤ M + 1 := staircase u e h q
  have w := cell_balance C x y
  omega

#print axioms lastNo_absent
#print axioms below_lastNo
#print axioms no_profile_above
#print axioms missing_lastNo
#print axioms lastNo_row
#print axioms lastNo_eq_iff
#print axioms staircase
#print axioms cell_balance
#print axioms two_column_bound

end GaloisForLFunctions.HTGeometry.Distinctions.Families
