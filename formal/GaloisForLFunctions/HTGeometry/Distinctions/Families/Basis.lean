import GaloisForLFunctions.HTGeometry.Distinctions.Families.GraphColumns
import GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary

/-!
# Restricting a list of generators

Discard repetitions, empty generators, and generators that do not
fit the principal restriction. The incidence patterns of the remaining
generators distinguish exactly the original column profiles there.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.Basis

variable {I J : Type*} {B : Set (Set I)} {K S R : Set I} {x : I}

def unions (B : Set (Set I)) := generated (Subtype.val : B → Set I)

def retain (G : J → Set I) (R : Set I) := {K ∈ Set.range G | K ⊆ R ∧ K.Nonempty}

def labels (B : Set (Set I)) (R : Set I) := affirmative B '' R

theorem retained (G : J → Set I) (R : Set I) :
    unions (retain G R) = below (generated G) R := by
  refine Set.ext fun S => ⟨fun s => ⟨?_,?_⟩,fun s x p => ?_⟩
  · intro i p
    obtain ⟨K,v,l⟩ := s i p
    obtain ⟨j,e⟩ := K.property.1
    exact ⟨j,e.symm ▸ v,e.symm ▸ l⟩
  · intro i p
    obtain ⟨K,v,_⟩ := s i p
    exact K.property.2.1 v
  obtain ⟨j,v,l⟩ := s.1 x p
  exact ⟨⟨G j,⟨j,rfl⟩,l.trans s.2,⟨x,v⟩⟩,v,l⟩

theorem in_unions (k : K ∈ B) : K ∈ unions B :=
  generator (Subtype.val : B → Set I) ⟨K,k⟩

theorem report_recovers (B : Set (Set I)) : Set.InjOn (report B) (unions B) := by
  have e : Set.range (Subtype.val : B → Set I) = B := by
    refine Set.ext fun K => ⟨?_,fun k => ⟨⟨K,k⟩,rfl⟩⟩
    rintro ⟨T,rfl⟩
    exact T.property
  have h := generator_reports (Subtype.val : B → Set I)
  rw [e] at h
  exact h

theorem column_size (B : Set (Set I)) (x : I) :
    (transpose (Subtype.val : B → Set I) x).ncard = (affirmative B x).ncard := by
  refine Set.ncard_congr (fun K _ => K.val) (fun K p => ⟨K.property,p⟩)
    (fun _ _ _ _ => Subtype.ext) ?_
  exact fun K k => ⟨⟨K,k.1⟩,k.2,rfl⟩

theorem mark_profile (B : Set (Set I)) (x : I) :
    Boundary.marks B (lastNo (unions B) x) = affirmative B x :=
  Set.ext fun _ => ⟨fun t => ⟨t.1,by_contra fun p => t.2 ((below_lastNo (in_unions t.1)).mpr p)⟩,
    fun t => ⟨t.1,fun p => lastNo_absent _ x (p t.2)⟩⟩

theorem label_row (k : K ∈ B) (l : K ⊆ R) :
    affirmative (labels B R) K = labels B K := by
  refine Set.ext fun _ => ⟨?_,?_⟩
  · rintro ⟨⟨x,_,rfl⟩,p⟩
    exact ⟨x,p.2,rfl⟩
  rintro ⟨x,p,rfl⟩
  exact ⟨⟨x,l p,rfl⟩,k,p⟩

variable [Finite I]

theorem label_rank (B : Set (Set I)) (R : Set I) :
    (labels B R).ncard = (profiles (unions B) R).ncard := by
  have l : Set.InjOn (Boundary.marks B) (unions B) := by
    intro S s T t e
    apply report_recovers B s t
    refine Set.ext fun K => ⟨fun q => ⟨q.1,?_⟩,fun q => ⟨q.1,?_⟩⟩
    · exact by_contra fun w => ((Set.ext_iff.mp e K).mpr ⟨q.1,w⟩).2 q.2
    exact by_contra fun w => ((Set.ext_iff.mp e K).mp ⟨q.1,w⟩).2 q.2
  have j : Set.InjOn (Boundary.marks B) (profiles (unions B) R) := by
    have a : profiles (unions B) R ⊆ unions B :=
      fun _ p => Boundary.profile_row (generated_closed _) (empty_generated _) p
    exact fun _ s _ t => l (a s) (a t)
  have h : Boundary.marks B '' profiles (unions B) R = labels B R := by
    refine Set.ext fun _ => ⟨?_,?_⟩
    · rintro ⟨_,⟨x,p,rfl⟩,rfl⟩
      exact ⟨x,p,(mark_profile B x).symm⟩
    rintro ⟨x,p,rfl⟩
    exact ⟨_,⟨x,p,rfl⟩,mark_profile B x⟩
  exact (congrArg Set.ncard h).symm.trans j.ncard_image

theorem large_column (b : R ∈ unions B) (m : R.Nonempty)
    (l : ∀ K ∈ B, K ⊆ R)
    (n : ∀ i, ¬ Abundant (unions B) i) : ∃ x ∈ R, 3 ≤ (affirmative B x).ncard := by
  have h : (active (Subtype.val : B → Set I)).Nonempty := by
    obtain ⟨z,p⟩ := m
    obtain ⟨K,q,_⟩ := b z p
    exact ⟨K,z,q⟩
  by_contra w
  have f (i) : (transpose (Subtype.val : B → Set I) i).ncard ≤ 2 := by
    rw [column_size]
    by_contra d
    have r : i ∈ R := by
      obtain ⟨K,k,p⟩ := (Set.ncard_pos (Set.toFinite (affirmative B i))).mp (by omega)
      exact l _ k p
    exact w ⟨i,r,by omega⟩
  obtain ⟨i,p⟩ := graph_abundant h f
  exact n i p

omit [Finite I] in
theorem negative_reports (B : Set (Set I)) (x : I) :
    report B '' negative (unions B) x ⊆ 𝒫 (negative B x) := by
  rintro _ ⟨S,s,rfl⟩
  exact Set.mem_powerset fun _ t => ⟨t.1,fun q => s.2 (t.2 q)⟩

omit [Finite I] in
theorem negative_report_count (B : Set (Set I)) (x : I) :
    (report B '' negative (unions B) x).ncard = (negative (unions B) x).ncard :=
  Set.InjOn.ncard_image (fun _ s _ t => report_recovers B s.1 t.1)

theorem negative_capacity (B : Set (Set I)) (x : I) :
    (negative (unions B) x).ncard ≤ 2 ^ (negative B x).ncard := by
  have m := Set.ncard_le_ncard (negative_reports B x)
  rwa [negative_report_count,Set.ncard_powerset] at m

/-- If all reports occur, omitting just one fitting generator exhibits
a column private to it among the surviving generators. -/
theorem private_label (h : (negative (unions B) x).ncard = 2 ^ (negative B x).ncard)
    (k : K ∈ negative B x) :
    ∃ z ∈ K, affirmative B z ∩ negative B x = {K} := by
  have t := Set.eq_of_subset_of_ncard_le (negative_reports B x) (by
    rw [negative_report_count,Set.ncard_powerset,h])
  have d : negative B x \ {K} ∈ 𝒫 (negative B x) := Set.mem_powerset Set.sdiff_subset
  obtain ⟨S,_,a⟩ := t.ge d
  have c : ¬ K ⊆ S := fun l => ((Set.ext_iff.mp a K).mp ⟨k.1,l⟩).2 rfl
  obtain ⟨z,m,w⟩ := Set.not_subset.mp c
  refine ⟨z,m,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨⟨k.1,m⟩,k⟩,fun T f => ?_⟩⟩
  exact by_contra fun b => w (((Set.ext_iff.mp a T).mpr ⟨f.2,b⟩).2 f.1.2)

#print axioms retained
#print axioms in_unions
#print axioms report_recovers
#print axioms column_size
#print axioms mark_profile
#print axioms label_row
#print axioms label_rank
#print axioms large_column
#print axioms negative_reports
#print axioms negative_report_count
#print axioms negative_capacity
#print axioms private_label

end GaloisForLFunctions.HTGeometry.Distinctions.Families.Basis
