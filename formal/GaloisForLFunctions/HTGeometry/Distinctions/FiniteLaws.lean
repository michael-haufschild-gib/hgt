import GaloisForLFunctions.HTGeometry.Distinctions.FirstLaws

/-!
# The support of a finite observation law

Each minimally informative law on a finite family reads the parity
on a unique subset of the first inputs. On any index set, this same
description holds for its effect on finite differences.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

variable {I : Type u} {B S T : Set I} {F : Operation B} {K : Set (Set I)}

theorem toggle_finite (s : S.Finite) (t : T.Finite) : (toggle S T).Finite :=
  (s.union t).subset (toggle_subset _ _)

theorem toggle_count (s : S.Finite) (t : T.Finite) :
    (toggle S T).ncard + (S ∩ T).ncard + (S ∩ T).ncard = S.ncard + T.ncard := by
  have a : Disjoint (toggle S T) (S ∩ T) :=
    Set.disjoint_left.mpr fun _ k w => k (iff_of_true w.1 w.2)
  have w : toggle S T ∪ S ∩ T = S ∪ T := by
    ext x
    simp only [mem_toggle,Set.mem_union,Set.mem_inter_iff]
    tauto
  rw [← Set.ncard_union_eq a (toggle_finite s t) (s.inter_of_left _),w]
  exact Set.ncard_union_add_ncard_inter _ _ s t

theorem toggle_even (s : S.Finite) (t : T.Finite) :
    Even (toggle S T).ncard ↔ (Even S.ncard ↔ Even T.ncard) := by
  rw [← Nat.even_add,← toggle_count s t,Nat.even_add,Nat.even_add]
  tauto

theorem insert_toggle {x : I} (h : x ∉ S) : insert x S = toggle {x} S := by
  ext y
  rw [Set.mem_insert_iff,mem_toggle,Set.mem_singleton_iff]
  by_cases n : y = x
  · subst y; tauto
  tauto

theorem inter_toggle (P S T : Set I) :
    P ∩ toggle S T = toggle (P ∩ S) (P ∩ T) := by
  ext i
  simp only [Set.mem_inter_iff,mem_toggle]
  tauto

def parity (P : Set I) : Set (Set I) := {D | Even (P ∩ D).ncard}

theorem parity_character (h : S.Finite) : Character (parity S) := by
  intro D E
  change Even (S ∩ toggle D E).ncard ↔ _
  rw [inter_toggle]
  exact toggle_even (h.inter_of_left _) (h.inter_of_left _)

theorem kept_parity (S : Set I) : kept (parity S) = S := by
  ext i
  change (¬Even (S ∩ {i}).ncard) ↔ _
  by_cases h : i ∈ S
  · rw [Set.inter_singleton_of_mem h,Set.ncard_singleton]
    exact iff_of_true (by rw [Nat.even_iff]; decide) h
  rw [Set.inter_singleton_of_notMem h,Set.ncard_empty]
  exact iff_of_false (fun k => k ⟨0,rfl⟩) h

theorem Character.finite_diff (k : Character K) (s : S.Finite) :
    S ∈ K ↔ Even (kept K ∩ S).ncard := by
  induction S, s using Set.Finite.induction_on with
  | empty =>
    rw [Set.inter_empty,Set.ncard_empty]
    exact iff_of_true k.linear.1 ⟨0,rfl⟩
  | @insert i S n t ih =>
    have f : (kept K ∩ S).Finite := t.subset Set.inter_subset_right
    rw [insert_toggle n,k,inter_toggle,toggle_even
      ((Set.finite_singleton i).subset Set.inter_subset_right) f,← ih]
    have p : i ∈ kept (parity (kept K)) ↔ i ∈ kept K := by rw [kept_parity]
    change (¬Even (kept K ∩ {i}).ncard) ↔ {i} ∉ K at p
    rw [not_iff_not.mp p]

theorem kept_subset (h : Natural F) (w : Small F) : kept (kernel F) ⊆ B :=
  fun _ k => by_contra fun n => k (Small.forgets h w (Set.singleton_subset_iff.mpr n))

theorem parity_valid (s : S.Finite) (p : S ⊆ B) : Valid B (parity S) := by
  apply character_valid (parity_character s)
  intro D d
  have z : S ∩ D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ k => d k.2 (p k.1)
  change Even (S ∩ D).ncard
  rw [z,Set.ncard_empty]
  exact ⟨0,rfl⟩

theorem parity_small (s : S.Finite) (p : S ⊆ B) : Small (parity_valid s p).law := by
  apply (small_iff (parity_valid s p).natural).mpr
  rw [(parity_valid s p).exact_kernel]
  refine ⟨parity_character s,fun D k => ?_⟩
  have z : S ∩ D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ j => k j.2 (p j.1)
  change Even (S ∩ D).ncard
  rw [z,Set.ncard_empty]
  exact ⟨0,rfl⟩

theorem Character.finite [Finite I] (k : Character K) : K = parity (kept K) :=
  Set.ext fun _ => k.finite_diff (Set.toFinite _)

theorem finite_narrow [Finite I] (h : Natural F) :
    Small F ↔ ∃! S : Set I, S ⊆ B ∧ kernel F = parity S := by
  constructor
  · intro w
    exact ⟨_,⟨kept_subset h w,((small_iff h).mp w).1.finite⟩,
      fun T i => by rw [i.2,kept_parity]⟩
  rintro ⟨S,⟨p,a⟩,_⟩
  have t := parity_valid (Set.toFinite S) p
  have e := Natural.ext h t.natural (a.trans t.exact_kernel.symm)
  rw [e]; exact parity_small (Set.toFinite S) p

def finiteLaws [Finite I] (B : Set I) :
    {F : Operation B // Natural F ∧ Small F} ≃ {S : Set I // S ⊆ B} where
  toFun F := ⟨kept (kernel F.val),kept_subset F.property.1 F.property.2⟩
  invFun S :=
    ⟨(parity_valid (Set.toFinite S.val) S.property).law,
      (parity_valid (Set.toFinite S.val) S.property).natural,
      parity_small (Set.toFinite S.val) S.property⟩
  left_inv F := by
    have k := ((small_iff F.property.1).mp F.property.2).1
    have p := parity_valid (Set.toFinite _) (kept_subset F.property.1 F.property.2)
    exact Subtype.ext (Natural.ext p.natural F.property.1 (p.exact_kernel.trans k.finite.symm))
  right_inv S := Subtype.ext ((congrArg kept
    (parity_valid (Set.toFinite _) S.property).exact_kernel).trans (kept_parity S.val))

#print axioms toggle_even
#print axioms parity_character
#print axioms kept_parity
#print axioms Character.finite_diff
#print axioms parity_valid
#print axioms parity_small
#print axioms finite_narrow
#print axioms finiteLaws

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
