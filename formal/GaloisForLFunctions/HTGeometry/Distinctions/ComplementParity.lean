import GaloisForLFunctions.HTGeometry.Distinctions.LawFiltration

/-!
# The cases in which a single difference always matters

Once any proper nonempty difference can be ignored, the finite
differences that vanish are exactly the even ones, unless every finite
difference vanishes. If all singletons matter, an infinite difference
can vanish only when its complement is finite. There are two possible
choices of parity on those complements.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

open Cardinal

variable {I : Type u} {K : Set (Set I)} {S T : Set I}

def extended (K : Set (Set I)) := {S | S ∈ K ∨ Sᶜ ∈ K}

theorem extended_invariant (w : Invariant K) : Invariant (extended K) := by
  intro e S
  change e ⁻¹' S ∈ K ∨ (e ⁻¹' S)ᶜ ∈ K ↔ S ∈ K ∨ Sᶜ ∈ K
  rw [← Set.preimage_compl,w,w]

theorem extended_linear (l : Linear K) : Linear (extended K) := by
  refine ⟨.inl l.1,?_⟩
  rintro S T (a|a) (b|b)
  · exact .inl (l.2 a b)
  · exact .inr (toggle_compl S T ▸ l.2 a b)
  · rw [toggle_commute]; exact .inr (toggle_compl T S ▸ l.2 b a)
  exact .inl (toggle_compls S T ▸ l.2 a b)

def withParity (I : Type u) (p : Prop) :=
  {S : Set I | S ∈ evenFinite I ∨ Sᶜ.Finite ∧ (Even Sᶜ.ncard ↔ p)}

theorem withParity_invariant (I : Type u) (p : Prop) : Invariant (withParity I p) := by
  intro e S
  simp only [withParity,Set.mem_setOf_eq,← Set.preimage_compl,finite_preimage,count_preimage,
    evenInvariant I e S]

theorem mixed {p : Prop} (i : S ∈ evenFinite I)
    (j : Tᶜ.Finite ∧ (Even Tᶜ.ncard ↔ p)) : toggle S T ∈ withParity I p := by
  right
  rw [← toggle_compl]
  exact ⟨toggle_finite i.1 j.1,(toggle_even i.1 j.1).trans (by
    have a := i.2
    have b := j.2
    tauto)⟩

theorem withParity_linear (I : Type u) (p : Prop) : Linear (withParity I p) := by
  refine ⟨.inl (evenLinear I).1,?_⟩
  rintro S T (a|a) (b|b)
  · exact .inl ((evenLinear I).2 a b)
  · exact mixed a b
  · rw [toggle_commute]; exact mixed b a
  rw [← toggle_compls]
  exact .inl ⟨toggle_finite a.1 b.1,(toggle_even a.1 b.1).mpr (a.2.trans b.2.symm)⟩

theorem no_large (w : Invariant K) (k : ¬Singles K) (i : S ∈ core K) : S = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x h =>
    no_singles w k x (i {x} (Set.singleton_subset_iff.mpr h))

theorem not_both (l : Linear K) (w : Invariant K) (k : ¬Singles K)
    (i : S ∈ K) : S.Finite ∨ Sᶜ.Finite := by
  by_contra h
  have a : ℵ₀ ≤ #S := le_of_not_gt fun q => h (.inl (Set.finite_coe_iff.mp
    (Cardinal.mk_lt_aleph0_iff.mp q)))
  have b : ℵ₀ ≤ #↥Sᶜ := le_of_not_gt fun q => h (.inr (Set.finite_coe_iff.mp
    (Cardinal.mk_lt_aleph0_iff.mp q)))
  rcases le_total #S #↥Sᶜ with j|j
  · have t := no_large w k (infinite_side l w a j (.inl i))
    exact h (.inl (by rw [t]; exact Set.finite_empty))
  have t := no_large w k (infinite_side l w b (by rw [compl_compl]; exact j)
    (.inr (by rw [compl_compl]; exact i)))
  exact h (.inr (by rw [t]; exact Set.finite_empty))

theorem complement_rule (l : Linear K) (w : Invariant K) (k : ¬Singles K) (m : Interior K)
    (u : S.Finite) (j : Sᶜ ∈ K) (t : T.Finite) :
    Tᶜ ∈ K ↔ (Even T.ncard ↔ Even S.ncard) := by
  rw [← l.shift j,toggle_compls,(finite_part l w k m (toggle_finite u t)).1,
    toggle_even u t,iff_comm (a := Even S.ncard)]

theorem parity_extensions (l : Linear K) (w : Invariant K) (k : ¬Singles K) (m : Interior K) :
    K = evenFinite I ∨ ∃ p : Prop, K = withParity I p := by
  by_cases g : ∃ T : Set I, T.Finite ∧ Tᶜ ∈ K
  · obtain ⟨T,t,j⟩ := g
    refine .inr ⟨Even T.ncard,Set.ext fun S => ?_⟩
    constructor
    · intro i
      rcases not_both l w k i with a|a
      · exact .inl ⟨a,(finite_part l w k m a).1.mp i⟩
      exact .inr ⟨a,(complement_rule l w k m t j a).mp (by rw [compl_compl]; exact i)⟩
    rintro (⟨a,b⟩|⟨a,b⟩)
    · exact (finite_part l w k m a).1.mpr b
    have z := (complement_rule l w k m t j a).mpr b
    rwa [compl_compl] at z
  left
  ext S
  refine ⟨fun i => ?_,fun a => (finite_part l w k m a.1).1.mpr a.2⟩
  have a := (not_both l w k i).resolve_right (fun t => g ⟨Sᶜ,t,by rw [compl_compl]; exact i⟩)
  exact ⟨a,(finite_part l w k m a).1.mp i⟩

#print axioms extended_invariant
#print axioms extended_linear
#print axioms withParity_invariant
#print axioms withParity_linear
#print axioms not_both
#print axioms complement_rule
#print axioms parity_extensions

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
