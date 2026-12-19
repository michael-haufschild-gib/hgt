import GaloisForLFunctions.HTGeometry.Distinctions.SurjectiveChanges

/-!
# The first partially fixed product

At a minimal obstruction of commuting involutions the full
product fixes some states and moves others. No nonempty
proper selection fixes any state at all. This forces the
two possible orbit types and the disappearance of one bit
on every orbit where the full product moves.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

namespace Obstruction

theorem partial_product (k : Obstruction F A) (h : CommutingInvolutions F A) :
    ∃ x y, move F A x = x ∧ move F A y ≠ y := by
  obtain ⟨D,d,x,y,p,q⟩ := (obstruction_iff h).mp k.1
  have l : A ⊆ D := by
    by_contra n
    have o := k.2 D ⟨d.2,n⟩
    exact q (congrFun (o.no_partial (h.down d.2).onto D (whole d.1) x p) y)
  exact (Set.Subset.antisymm d.2 l) ▸ (show ∃ x y, move F D x = x ∧ move F D y ≠ y from ⟨x,y,p,q⟩)

theorem exact_loop (k : Obstruction F A) (h : CommutingInvolutions F A)
    (d : D ∈ parts A) (p : move F D x = x) : D = ∅ ∨ D = A := by
  by_cases n : A ⊆ D
  · exact Or.inr (Set.Subset.antisymm d.2 n)
  left
  have e := (k.2 D ⟨d.2,n⟩).no_partial (h.down d.2).onto D (whole d.1) x p
  obtain ⟨u,v,a,b⟩ := k.partial_product h
  have w := whole k.finite
  have r := (parts_linear A).2 w d
  have m : move F (toggle A D) = move F A := by
    rw [h.combine w d,e]; rfl
  have t : A ⊆ toggle A D := by
    by_contra l
    exact ((obstruction_iff (h.down r.2)).mpr
      ⟨_,whole r.1,u,v,by rw [m]; exact a,by rw [m]; exact b⟩) (k.2 _ ⟨r.2,l⟩)
  exact Set.eq_empty_iff_forall_notMem.mpr fun i g => t (d.2 g) (iff_of_true (d.2 g) g)

theorem no_relations (k : Obstruction F A) (h : CommutingInvolutions F A) :
    identities F A = {∅} := by
  ext D
  constructor
  · rintro ⟨d,e⟩
    obtain ⟨x,y,_,b⟩ := k.partial_product h
    rcases k.exact_loop h d (congrFun e x) with t|rfl
    · exact t
    exact (b (congrFun e y)).elim
  rintro rfl
  exact (h.all_linear).1

theorem all_loops (k : Obstruction F A) (h : CommutingInvolutions F A) :
    localLoops F A = {∅,A} := by
  obtain ⟨x,_,a,_⟩ := k.partial_product h
  ext D
  constructor
  · rintro ⟨d,u,t⟩
    exact k.exact_loop h d t
  rintro (rfl|rfl)
  · exact ⟨(parts_linear A).1,x,by rw [move_zero]; rfl⟩
  exact ⟨whole k.finite,x,a⟩

theorem loop_hull (k : Obstruction F A) (h : CommutingInvolutions F A) :
    hull (localLoops F A) = {∅,A} := by
  rw [k.all_loops h]
  refine Set.Subset.antisymm (hull_le ?_ Set.Subset.rfl) into_hull
  refine ⟨Or.inl rfl,?_⟩
  rintro D E (rfl|rfl) (rfl|rfl) <;> simp [toggle_zero,zero_toggle,toggle_same]

theorem loses_antipodes (k : Obstruction F A) (h : CommutingInvolutions F A) :
    lost F A y x ↔ y = x ∨ y = move F A x := by
  rw [all_lost h,k.loop_hull h]
  constructor
  · rintro ⟨_,(rfl|rfl),t⟩
    · rw [move_zero] at t
      exact Or.inl t.symm
    exact Or.inr t.symm
  rintro (rfl|rfl)
  · exact ⟨∅,Or.inl rfl,by rw [move_zero]; rfl⟩
  exact ⟨A,Or.inr rfl,rfl⟩

theorem reversals (k : Obstruction F A) (h : CommutingInvolutions F A) :
    D ∈ allowed F A ↔ D ⊆ A ∧ Even D.ncard := by
  change (D ⊆ A ∧ localLoops F A ⊆ vanishes D) ↔ _
  rw [k.all_loops h,Set.pair_subset_iff,and_iff_right (vanishes_linear _).1]
  refine and_congr_right fun d => ?_
  change (A.Finite ∧ Even (D ∩ A).ncard) ↔ _
  rw [Set.inter_eq_left.mpr d,and_iff_right k.finite]

end Obstruction

#print axioms Obstruction.partial_product
#print axioms Obstruction.exact_loop
#print axioms Obstruction.no_relations
#print axioms Obstruction.all_loops
#print axioms Obstruction.loop_hull
#print axioms Obstruction.loses_antipodes
#print axioms Obstruction.reversals

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
