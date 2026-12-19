import GaloisForLFunctions.HTGeometry.Distinctions.Families.DoubleCollision

/-!
# Counting ambiguity after a change of coordinates

Each row reports the selected legal rows it contains. A union is
labelled by the union of the two reports. Several labels for the
same union measure information lost in recovering the actual row.
-/

open scoped Classical FinsetFamily
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C P : Set (Set I)} {R S T : Set I} {x y : I}

def report (P : Set (Set I)) (S : Set I) := {K ∈ P | K ⊆ S}

def labelled (C P : Set (Set I)) (x y : I) :=
  {a : Set I × Set (Set I) | ∃ S ∈ opposite C x y, ∃ T ∈ opposite C y x,
    (S ∪ T,report P S ∪ report P T) = a}

def dualLoss (C P : Set (Set I)) (x y : I) :=
  (labelled C P x y).ncard - (Prod.fst '' labelled C P x y).ncard

theorem report_core (p : P ⊆ C) (S T : Set I) :
    report P (core C (S ∩ T)) = report P S ∩ report P T := by
  refine Set.ext fun K => ⟨fun k => ?_,fun k => ?_⟩
  · have l := k.2.trans (core_subset _ _)
    exact ⟨⟨k.1,l.trans Set.inter_subset_left⟩,k.1,l.trans Set.inter_subset_right⟩
  exact ⟨k.1.1,fun _ m => core_at.mpr
    ⟨K,p k.1.1,m,fun _ q => ⟨k.1.2 q,k.2.2 q⟩⟩⟩

theorem report_below (p : P ⊆ C) (s : S ∈ below C R) :
    report (P ∩ below C R) S = report P S :=
  Set.ext fun _ => ⟨fun t => ⟨t.1.1,t.2⟩,
    fun t => ⟨⟨t.1,p t.1,t.2.trans s.2⟩,t.2⟩⟩

theorem report_injective (C : Set (Set I)) : Set.InjOn (report C) C := by
  intro S s T t e
  exact Set.Subset.antisymm
    (((Set.ext_iff.mp e S).mp ⟨s,Set.Subset.rfl⟩).2)
    (((Set.ext_iff.mp e T).mpr ⟨t,Set.Subset.rfl⟩).2)

theorem generator_reports {J : Type*} (G : J → Set I) :
    Set.InjOn (report (Set.range G)) (generated G) := by
  intro S s T t e
  refine denied_injective G s t (Set.ext fun j => ⟨fun n q => ?_,fun n q => ?_⟩)
  · exact n (((Set.ext_iff.mp e (G j)).mpr ⟨⟨j,rfl⟩,q⟩).2)
  exact n (((Set.ext_iff.mp e (G j)).mp ⟨⟨j,rfl⟩,q⟩).2)

theorem labelled_rows (u : UnionClosed C) (P : Set (Set I)) (x y : I) :
    Prod.fst '' labelled C P x y ⊆ bothYes C x y := by
  rintro _ ⟨_,⟨S,s,T,t,rfl⟩,rfl⟩
  exact ⟨⟨u _ s.1.1 _ t.1.1,Or.inr t.2⟩,Or.inl s.2⟩

theorem restrict_report (p : P ⊆ C) (R : Set I)
    (j : Set.InjOn (report P) (opposite C x y)) :
    Set.InjOn (report (P ∩ below C R)) (opposite (below C R) x y) := by
  intro S s T t e
  rw [report_below p s.1.1,report_below p t.1.1] at e
  exact j (opposite_mono (below_sub _ _) _ _ s) (opposite_mono (below_sub _ _) _ _ t) e

variable [Finite I]

theorem dualLoss_below (p : P ⊆ C) (R : Set I) (x y : I) :
    dualLoss (below C R) (P ∩ below C R) x y ≤ dualLoss C P x y := by
  refine image_loss_mono Prod.fst ?_
  rintro _ ⟨S,s,T,t,rfl⟩
  rw [report_below p s.1.1,report_below p t.1.1]
  exact ⟨S,opposite_mono (below_sub _ _) _ _ s,T,opposite_mono (below_sub _ _) _ _ t,rfl⟩

/-- The intersection of the two reports is a report of a 00 row.
The union is recovered from its label. No separation is assumed. -/
theorem report_product (u : UnionClosed C) (e : ∅ ∈ C) (p : P ⊆ C) (x y : I) :
    (report P '' opposite C x y).ncard * (report P '' opposite C y x).ncard ≤
      (bothNo C x y).ncard * (labelled C P x y).ncard := by
  let A := (Set.toFinite (report P '' opposite C x y)).toFinset
  let B := (Set.toFinite (report P '' opposite C y x)).toFinset
  have m : (report P '' bothNo C x y).ncard ≤ (bothNo C x y).ncard := Set.ncard_image_le
  have n : (Prod.snd '' labelled C P x y).ncard ≤ (labelled C P x y).ncard :=
    Set.ncard_image_le
  refine le_trans ?_ (Nat.mul_le_mul m n)
  rw [Set.ncard_eq_toFinset_card,Set.ncard_eq_toFinset_card (report P '' opposite C y x),
    Set.ncard_eq_toFinset_card (report P '' bothNo C x y),
    Set.ncard_eq_toFinset_card (Prod.snd '' labelled C P x y)]
  refine (Finset.le_card_infs_mul_card_sups A B).trans
    (Nat.mul_le_mul (Finset.card_le_card ?_) (Finset.card_le_card ?_))
  · intro Q q
    obtain ⟨_,s,_,t,rfl⟩ := Finset.mem_infs.mp q
    obtain ⟨S,a,rfl⟩ := (Set.Finite.mem_toFinset _).mp s
    obtain ⟨T,b,rfl⟩ := (Set.Finite.mem_toFinset _).mp t
    exact (Set.Finite.mem_toFinset _).mpr
      ⟨core C (S ∩ T),⟨⟨core_mem u e _,fun h => a.1.2 (core_subset C _ h).1⟩,
        fun h => b.1.2 (core_subset C _ h).2⟩,report_core p S T⟩
  intro Q q
  obtain ⟨_,s,_,t,rfl⟩ := Finset.mem_sups.mp q
  obtain ⟨S,a,rfl⟩ := (Set.Finite.mem_toFinset _).mp s
  obtain ⟨T,b,rfl⟩ := (Set.Finite.mem_toFinset _).mp t
  exact (Set.Finite.mem_toFinset _).mpr ⟨_,⟨S,a,T,b,rfl⟩,rfl⟩

theorem label_count (u : UnionClosed C) (e : ∅ ∈ C) (p : P ⊆ C)
    (w : ¬ Abundant C y) (a : Abundant (negative C x) y)
    (i : Set.InjOn (report P) (opposite C x y))
    (j : Set.InjOn (report P) (opposite C y x)) :
    (bothYes C x y).ncard + gain C x y + shortfall C y ≤ (labelled C P x y).ncard := by
  have h := report_product u e p x y
  rw [i.ncard_image,j.ncard_image] at h
  have m : 0 < (bothNo C x y).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨∅,⟨e,Set.notMem_empty _⟩,Set.notMem_empty _⟩
  obtain ⟨b,c⟩ := gain_cells w a
  rw [← c]
  have t : (bothNo C x y).ncard ≤ (opposite C x y).ncard := by omega
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ t).trans h) m

#print axioms report_core
#print axioms report_below
#print axioms report_injective
#print axioms generator_reports
#print axioms labelled_rows
#print axioms restrict_report
#print axioms dualLoss_below
#print axioms report_product
#print axioms label_count

end GaloisForLFunctions.HTGeometry.Distinctions.Families
