import GaloisForLFunctions.HTGeometry.Distinctions.LostEvents

/-!
# An exact population test for dependence on every reading

Under first readings, a failure of reconstruction from all proper
population totals exists exactly when one fact becomes undecidable
everywhere. A single witness per joint outcome suffices for the
integer contrast, regardless of multiplicities of histories.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

open Observations
variable {I X : Type*} {F : I → Setoid X} {A : Set I} {o x y : X}
  {P : Set X} {D : Set A}

section Weight
variable [Fintype A] [Fintype X]

def signOf (D : Set A) : ℤ := if Even D.ncard then 1 else -1

def weight (a : Set A → X) (x : X) : ℤ :=
  ∑ D, if a D = x then signOf D else 0

theorem total_weight (a : Set A → X) (C : Set X) :
    total (weight a) C = ∑ D, if a D ∈ C then signOf D else 0 := by
  have t (x : X) : (if x ∈ C then weight a x else 0) =
      ∑ D, if a D = x then (if a D ∈ C then signOf D else 0) else 0 := by
    unfold weight
    by_cases k : x ∈ C
    · rw [if_pos k]
      refine Finset.sum_congr rfl fun D _ => ?_
      by_cases e : a D = x
      · subst x; rw [if_pos k]
      rw [if_neg e,if_neg e]
    rw [if_neg k]
    symm
    apply Finset.sum_eq_zero
    intro D _
    by_cases e : a D = x
    · subst x; simp only [if_neg k,ite_self]
    rw [if_neg e]
  unfold total
  simp only [t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]

omit [Fintype X] in
theorem sign_switch (i : A) (D : Set A) :
    signOf (toggle {i} D) = -signOf D := by
  unfold signOf
  have e : Even (toggle {i} D).ncard ↔ ¬Even D.ncard :=
    completion_iff.mp (even_completes A) i D
  by_cases v : Even D.ncard <;> simp [e,v]

omit [Fintype X] in
theorem vanishes (i : A) (u : Set A → ℤ) (g : ∀ D, u (toggle {i} D) = -u D) :
    ∑ D, u D = 0 := by
  let e : Equiv.Perm (Set A) := ⟨toggle {i},toggle {i},toggle_twice _,toggle_twice _⟩
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact (Finset.sum_congr rfl (fun D _ => (g D).symm)).trans (Equiv.sum_comp e u)

theorem contrast_of_section (n : ∀ i : A, Narrow (F i.val)) {a : Set A → X}
    (k : Function.RightInverse a (pattern F A o)) : Essential F (weight a) A := by
  constructor
  · refine ⟨o,?_⟩
    rw [total_weight,Finset.sum_eq_single ∅]
    · rw [if_pos ((full_block_iff n o _ _).mpr ((anchor _ _ _).trans (k _).symm)),
        signOf,Set.ncard_empty,if_pos (show Even 0 from ⟨0,rfl⟩)]
      exact one_ne_zero
    · intro D _ m
      apply if_neg
      intro v
      exact m ((k D).symm.trans (((full_block_iff n o _ _).mp v).symm.trans (anchor _ _ _)))
    exact fun h => (h (Finset.mem_univ _)).elim
  rintro B l ⟨x,r⟩ i p
  by_contra v
  apply r
  rw [total_weight]
  apply vanishes ⟨i,p⟩
  intro D
  have same : a (toggle {⟨i,p⟩} D) ∈ block F B x ↔ a D ∈ block F B x := by
    rw [block_iff n o x _ l,block_iff n o x _ l,k _,k _]
    have b (j : A) (h : j.val ∈ B) : j ∈ toggle {⟨i,p⟩} D ↔ j ∈ D := by
      rw [mem_toggle,Set.mem_singleton_iff]
      have u : j ≠ ⟨i,p⟩ := by rintro rfl; exact v h
      tauto
    exact ⟨fun w j h => (w j h).trans (b j h),fun w j h => (w j h).trans (b j h).symm⟩
  rw [same,sign_switch]
  split
  · rfl
  exact (neg_zero).symm

end Weight

variable [Fintype X]

theorem contrast_exists (o : X) (n : ∀ i : A, Narrow (F i.val)) :
    (∃ w : X → ℤ, Essential F w A) ↔ A.Finite ∧ Function.Surjective (pattern F A o) := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨y,d⟩ := h.1
    haveI : Finite A := h.finite
    exact ⟨h.finite,(even_needed n (h.onto d)).onto o⟩
  rintro ⟨t,u⟩
  haveI : Finite A := t
  letI := Fintype.ofFinite A
  obtain ⟨a,k⟩ := u.hasRightInverse
  exact ⟨_,contrast_of_section n k⟩

theorem population_test [Nonempty X] (n : ∀ i : A, Narrow (F i.val)) :
    (∃ w : X → ℤ, Essential F w A) ↔ A.Finite ∧ ∃ P, Needs F A P := by
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  rw [contrast_exists o n]
  exact and_congr_right fun t => by
    haveI : Finite A := t
    exact (truth_exists n o).symm

#print axioms total_weight
#print axioms vanishes
#print axioms contrast_of_section
#print axioms contrast_exists
#print axioms population_test

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
