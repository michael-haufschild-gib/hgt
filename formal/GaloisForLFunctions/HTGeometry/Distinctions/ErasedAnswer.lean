import GaloisForLFunctions.HTGeometry.Distinctions.ForcedPatterns

/-!
# One missing reading and the law on finite changes

A set of reports may be specified without arithmetic. On erasing
any one answer every remaining pattern has exactly one completion.
This is equivalent to alternating on one-place edits. The sign
on each component of finite changes is then fixed by one value.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

variable {I : Type*} {C : Set (Set I)} {S T : Set I}

def Completes (C : Set (Set I)) :=
  ∀ i : I, ∀ S : Set I, ∃! T : Set I, T ∈ C ∧ SameExcept i T S

def Alternates (C : Set (Set I)) :=
  ∀ i : I, ∀ S : Set I, toggle {i} S ∈ C ↔ S ∉ C

theorem completion_iff : Completes C ↔ Alternates C := by
  constructor
  · intro h i S
    obtain ⟨T,⟨u,e⟩,l⟩ := h i S
    refine ⟨fun v w => changed_bit i S ?_,fun k => ?_⟩
    · exact (l _ ⟨v,(two_lifts _ _ _).mpr (.inr rfl)⟩).trans
        (l _ ⟨w,(two_lifts _ _ _).mpr (.inl rfl)⟩).symm
    have q := ((two_lifts _ _ _).mp e).resolve_left fun j => k (j ▸ u)
    exact q ▸ u
  intro h i S
  by_cases p : S ∈ C
  · refine ⟨S,⟨p,(two_lifts _ _ _).mpr (.inl rfl)⟩,?_⟩
    rintro T ⟨u,e⟩
    exact ((two_lifts _ _ _).mp e).resolve_right fun k => (h i S).mp (k ▸ u) p
  refine ⟨_,⟨(h i S).mpr p,(two_lifts _ _ _).mpr (.inr rfl)⟩,?_⟩
  rintro T ⟨u,e⟩
  exact ((two_lifts _ _ _).mp e).resolve_left fun k => p (k ▸ u)

theorem Completes.edit (h : Completes C) (S : Set I) {D : Set I} (d : D.Finite) :
    toggle D S ∈ C ↔ (Even D.ncard ↔ S ∈ C) := by
  induction D,d using Set.Finite.induction_on with
  | empty =>
    rw [zero_toggle,Set.ncard_empty]
    have z : Even (0 : ℕ) := ⟨0,rfl⟩
    tauto
  | @insert i D n t ih =>
    rw [Set.ncard_insert_of_notMem n t,insert_toggle n,toggle_assoc,
      completion_iff.mp h,ih,Nat.even_add_one]
    tauto

theorem finite_completion [Finite I] :
    Completes C ↔ ∀ S : Set I, S ∈ C ↔ (Even S.ncard ↔ ∅ ∈ C) := by
  constructor
  · intro h S
    simpa only [toggle_zero] using h.edit ∅ (Set.toFinite S)
  intro k
  apply completion_iff.mpr
  intro i S
  rw [k,k S,toggle_even (Set.finite_singleton _) (Set.toFinite S),Set.ncard_singleton]
  have p := Nat.not_even_one
  tauto

def evenReports (I : Type*) := {D : Set I | Even D.ncard}

theorem even_completes (I : Type*) [Finite I] : Completes (evenReports I) := by
  refine finite_completion.mpr fun S => ?_
  have z : ∅ ∈ evenReports I := by
    change Even (∅ : Set I).ncard
    rw [Set.ncard_empty]
    exact ⟨0,rfl⟩
  exact ⟨fun h => iff_of_true h z,fun h => h.mpr z⟩

theorem finite_form [Finite I] : Completes C ↔ C = evenReports I ∨ C = (evenReports I)ᶜ := by
  constructor
  · intro h
    by_cases e : ∅ ∈ C
    · exact .inl (Set.ext fun S => (finite_completion.mp h S).trans
        ⟨fun r => r.mpr e,fun r => iff_of_true r e⟩)
    exact .inr (Set.ext fun S => (finite_completion.mp h S).trans
      ⟨fun r s => e (r.mp s),fun r => iff_of_false r e⟩)
  rintro (rfl|rfl)
  · exact even_completes _
  apply completion_iff.mpr
  intro i S
  rw [Set.mem_compl_iff,Set.mem_compl_iff,completion_iff.mp (even_completes I)]

variable {X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A : Set I} {o : X}

def side (F : I → Setoid X) (w : X → R) (A : Set I) (o : X) :=
  {D | excess F w A o D = total w (block F A o)}

theorem Essential.side_eq [IsAddTorsionFree R] (h : Essential F w A)
    (a : total w (block F A o) ≠ 0) : side F w A o = evenReports A := by
  ext D
  change excess F w A o D = _ ↔ Even D.ncard
  rw [h.alternating]
  by_cases g : Even D.ncard
  · exact iff_of_true (if_pos g) g
  rw [if_neg g]
  exact iff_of_false (neg_ne_self.mpr a) g

theorem Essential.completes [IsAddTorsionFree R] (h : Essential F w A)
    (a : total w (block F A o) ≠ 0) : Completes (side F w A o) := by
  haveI : Finite A := h.finite
  rw [h.side_eq a]
  exact even_completes _

#print axioms completion_iff
#print axioms Completes.edit
#print axioms finite_completion
#print axioms finite_form
#print axioms Essential.side_eq
#print axioms Essential.completes

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
