import GaloisForLFunctions.HTGeometry.Distinctions.TailChoices
import GaloisForLFunctions.HTGeometry.Distinctions.OrderDifferences

/-!
# Real changes and their elementary supports

Record only the set of places at which two permissible reports
disagree. The possible finite differences and their action on
every report follow from unique recovery of any erased answer.
A minimal nontrivial change has exactly two places.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

variable {I : Type*} {C K L : Set (Set I)} {S T D E : Set I}

/-- Differences observed somewhere. -/
def changes (C : Set (Set I)) :=
  {D : Set I | D.Finite ∧ ∃ S ∈ C, ∃ T ∈ C, toggle S T = D}

/-- Differences executable everywhere, including on a different component. -/
def motions (C : Set (Set I)) :=
  {D : Set I | D.Finite ∧ ∀ S, toggle D S ∈ C ↔ S ∈ C}

theorem Completes.nonempty [Nonempty I] (h : Completes C) : C.Nonempty := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨S,⟨p,_⟩,_⟩ := h i ∅
  exact ⟨S,p⟩

theorem Completes.moves (h : Completes C) (d : D ∈ evenFinite I) (S : Set I) :
    toggle D S ∈ C ↔ S ∈ C := by
  rw [h.edit S d.1]
  have k := d.2
  tauto

theorem Completes.changes_eq (h : Completes C) (a : C.Nonempty) :
    changes C = evenFinite I := by
  ext D
  constructor
  · rintro ⟨u,S,p,T,q,rfl⟩
    exact ⟨u,((h.same_tail u).mp p).mpr q⟩
  intro d
  obtain ⟨S,p⟩ := a
  exact ⟨d.1,_,(h.moves d S).mpr p,S,p,return_diff D S⟩

theorem Completes.motions_eq (h : Completes C) : motions C = evenFinite I := by
  ext D
  refine ⟨fun k => ⟨k.1,?_⟩,fun d => ⟨d.1,h.moves d⟩⟩
  have w := (h.edit ∅ k.1).symm.trans (k.2 ∅)
  tauto

theorem Completes.transport (h : Completes C) (a : S ∈ C) (b : T ∈ C)
    (d : (toggle S T).Finite) : ∃! D ∈ motions C, toggle D S = T := by
  rw [h.motions_eq]
  refine ⟨toggle T S,⟨?_,return_diff T S⟩,?_⟩
  · rw [toggle_commute]
    exact ⟨d,((h.same_tail d).mp a).mpr b⟩
  rintro U ⟨_,rfl⟩
  exact (return_diff U S).symm

theorem pair_even {i j : I} (n : i ≠ j) : ({i,j} : Set I) ∈ evenFinite I :=
  ⟨(Set.finite_singleton _).insert _,by rw [Set.ncard_pair n]; exact ⟨1,rfl⟩⟩

theorem join_two {i j : I} (n : i ≠ j) (a : i ∉ S) (b : j ∉ S) :
    insert i (insert j S) = toggle {i,j} S := by
  rw [insert_toggle (show i ∉ insert j S from fun p => a (p.resolve_left n)),
    insert_toggle b,← toggle_assoc,Observations.Maps.singleton_sum n]

/-- Simultaneous induction on even sets and odd sets with one fresh place. -/
theorem even_induction (P : Set I → Prop) (z : P ∅)
    (step : ∀ i j : I, ∀ U : Set I, i ≠ j → i ∉ U → j ∉ U →
      U ∈ evenFinite I → P U → P (insert i (insert j U)))
    (d : D ∈ evenFinite I) : P D := by
  have both (V : Set I) (v : V.Finite) :
      (Even V.ncard → P V) ∧ (¬ Even V.ncard → ∀ i ∉ V, P (insert i V)) := by
    induction V,v using Set.Finite.induction_on with
    | empty =>
      rw [Set.ncard_empty]
      exact ⟨fun _ => z,fun n => (n ⟨0,rfl⟩).elim⟩
    | @insert j U b u ih =>
      rw [Set.ncard_insert_of_notMem b u,Nat.even_add_one,not_not]
      exact ⟨fun w => ih.2 w j b,fun w i a =>
        step i j U (fun p => a (.inl p)) (fun p => a (.inr p)) b ⟨u,w⟩ (ih.1 w)⟩
  exact (both D d.1).1 d.2

theorem contains_pair (d : D ∈ evenFinite I) (v : D.Nonempty) :
    ∃ i j : I, i ≠ j ∧ {i,j} ⊆ D := by
  refine even_induction (fun S => S.Nonempty → ∃ i j, i ≠ j ∧ ({i,j} : Set I) ⊆ S)
    (fun a => (a.ne_empty rfl).elim) ?_ d v
  exact fun i j _ n _ _ _ _ _ => ⟨i,j,n,Set.pair_subset_iff.mpr ⟨.inl rfl,.inr (.inl rfl)⟩⟩

theorem least_even (d : D ∈ evenFinite I) (v : D.Nonempty) {i j : I}
    (l : D ⊆ {i,j}) : D = {i,j} := by
  obtain ⟨a,b,n,p⟩ := contains_pair d v
  have u := Set.pair_subset_iff.mp (p.trans l)
  have q := Set.pair_subset_iff.mp p
  refine Set.Subset.antisymm l (Set.pair_subset_iff.mpr ?_)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u
  rcases u with ⟨rfl|rfl,rfl|rfl⟩ <;> first | exact (n rfl).elim | exact q | exact q.symm

theorem Completes.least (h : Completes C) (a : C.Nonempty) :
    D ∈ changes C ∧ D.Nonempty ∧ (∀ T ∈ changes C, T ⊆ D → T.Nonempty → T = D) ↔
      D.ncard = 2 := by
  rw [h.changes_eq a,Set.ncard_eq_two]
  constructor
  · rintro ⟨d,v,k⟩
    obtain ⟨i,j,n,p⟩ := contains_pair d v
    exact ⟨i,j,n,(k _ (pair_even n) p ⟨i,.inl rfl⟩).symm⟩
  rintro ⟨i,j,n,rfl⟩
  exact ⟨pair_even n,⟨i,.inl rfl⟩,fun _ d l v => least_even d v l⟩

#print axioms Completes.changes_eq
#print axioms Completes.motions_eq
#print axioms Completes.transport
#print axioms even_induction
#print axioms Completes.least

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
