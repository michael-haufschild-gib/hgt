import GaloisForLFunctions.HTGeometry.Distinctions.PositivePopulations

/-!
# Simultaneous realization and nonnegative gluing

Use single occupied records to extract a necessary condition on any
family of observations. At all shattered regions together the condition
is sufficient and it says that the original records form one subcube.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

def ExtendsRecords (C H : Set (Set I)) :=
  ∀ S, (∀ A ∈ H, ∃ T ∈ C, T ∈ block entry A S) →
    ∃ T ∈ C, ∀ A ∈ H, T ∈ block entry A S

variable {z : Set I → Set I → R}

theorem PositiveGlue.extends_records [Nontrivial R] (g : PositiveGlue C H R)
    (h : H.Nonempty) : ExtendsRecords C H := by
  intro S t
  obtain ⟨r,p⟩ := exists_gt (0 : R)
  have picks (A : Set I) : ∃ T, A ∈ H → T ∈ C ∧ T ∈ block entry A S := by
    by_cases a : A ∈ H
    · obtain ⟨T,k⟩ := t A a
      exact ⟨_,fun _ => k⟩
    exact ⟨S,fun u => (a u).elim⟩
  choose f k using picks
  let z := fun A => pointMass (f A) r
  have m (A) (a : A ∈ H) : Agree (pointMass S r) (z A) A := point_agree r (k _ a).2
  have d : Compatible C H z := ⟨fun _ a => point_supported (k _ a).1 _,
    fun _ a _ b => ((m _ a).mono Set.inter_subset_left).symm.trans
      ((m _ b).mono Set.inter_subset_right)⟩
  obtain ⟨w,j,o⟩ := g z d (fun _ _ => point_positive _ p.le)
  have l (A) (a : A ∈ H) := (j.2 A a).trans (m _ a).symm
  obtain ⟨B,b⟩ := h
  obtain ⟨T,u⟩ := mass_ne_zero (show moment w ∅ ≠ 0 by
    rw [(l _ b).sample (Set.empty_subset _),point_empty]; exact p.ne')
  exact ⟨T,by_contra fun n => u (j.1 _ n),fun _ a => o.concentrated (l _ a) u⟩

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem dominant (a : A ∈ H) (m : ∀ D ∈ shattered C, D ∈ observed H → D ⊆ A)
    (k : Compatible C H z) : Joint C H z (z A) :=
  (joint_iff k (k.1 _ a)).mpr fun D d p => (k.value_at a (m D d p)).symm

omit [IsOrderedAddMonoid R] in
theorem positive_largest (a : A ∈ H) (m : ∀ D ∈ shattered C, D ∈ observed H → D ⊆ A) :
    PositiveGlue C H R :=
  fun _ k p => ⟨_,dominant a m k,p _ a⟩

omit [IsOrderedAddMonoid R] in
theorem positive_no_views (C : Set (Set I)) : PositiveGlue C ∅ R :=
  fun _ _ _ => ⟨0,⟨fun _ _ => rfl,fun _ a => a.elim⟩,fun _ => le_rfl⟩

theorem positive_test [Nontrivial R] (h : C.Nonempty) :
    PositiveGlue C (shattered C) R ↔ active C ∈ shattered C := by
  refine ⟨fun k S => ?_,fun a => positive_largest a fun _ d _ => in_active d⟩
  obtain ⟨T,t,g⟩ := k.extends_records ⟨_,vacuous h.choose_spec⟩ S (fun _ a => a S)
  exact ⟨T,t,fun i a => g {i} a i rfl⟩

theorem positive_test_all [Nontrivial R] :
    PositiveGlue C (shattered C) R ↔ C = ∅ ∨ active C ∈ shattered C := by
  by_cases e : C = ∅
  · have f : shattered C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ t => by
      obtain ⟨T,k,_⟩ := t ∅
      rw [e] at k; exact k
    rw [f]
    exact iff_of_true (positive_no_views C) (.inl e)
  rw [positive_test (Set.nonempty_iff_ne_empty.mpr e),or_iff_right e]

#print axioms PositiveGlue.extends_records
#print axioms dominant
#print axioms positive_largest
#print axioms positive_test
#print axioms positive_test_all

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
