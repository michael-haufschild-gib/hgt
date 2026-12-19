import GaloisForLFunctions.HTGeometry.Distinctions.ErasedAnswer
import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteOutput

/-!
# Complete classification of the choices at infinity

A one-answer completion is a choice of one alternating class
in each component of finite changes. On an infinite index
set the components have the cardinality of the powerset as
an index family. No choice is invariant under all permutations.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

variable {I : Type*} {C : Set (Set I)} {S T U : Set I}

theorem join_diff (S T U : Set I) :
    toggle (toggle S T) (toggle T U) = toggle S U := by
  rw [toggle_assoc,toggle_twice]

theorem return_diff (S T : Set I) : toggle (toggle S T) T = S := by
  rw [toggle_assoc,toggle_same,toggle_zero]

def finiteChanges (I : Type*) : Setoid (Set I) where
  r S T := (toggle S T).Finite
  iseqv := by
    refine ⟨fun S => by rw [toggle_same]; exact Set.finite_empty,?_,?_⟩
    · intro S T h
      rw [toggle_commute]; exact h
    intro S T U a b
    rw [← join_diff S T U]
    exact toggle_finite a b

abbrev Tail (I : Type*) := Quotient (finiteChanges I)
abbrev tail (S : Set I) := Quotient.mk (finiteChanges I) S

theorem tail_eq : tail S = tail T ↔ (toggle S T).Finite :=
  ⟨Quotient.exact,fun r => Quotient.sound (s := finiteChanges I) r⟩

theorem tail_move (d : S.Finite) (T : Set I) : tail (toggle S T) = tail T := by
  rw [tail_eq,return_diff]
  exact d

theorem base_diff (S : Set I) : (toggle S (tail S).out).Finite :=
  tail_eq.mp (Quotient.out_eq (tail S)).symm

def chooseSide (u : Set (Tail I)) :=
  {S : Set I | Even (toggle S (tail S).out).ncard ↔ tail S ∈ u}

theorem complete_side (u : Set (Tail I)) : Completes (chooseSide u) := by
  apply completion_iff.mpr
  intro i S
  simp only [chooseSide,Set.mem_setOf_eq,tail_move (Set.finite_singleton i)]
  rw [toggle_assoc,toggle_even (Set.finite_singleton _) (base_diff S),Set.ncard_singleton]
  have e := Nat.not_even_one
  tauto

def choices (I : Type*) : {C : Set (Set I) // Completes C} ≃ Set (Tail I) where
  toFun C := {t | t.out ∈ C.val}
  invFun u := ⟨_,complete_side u⟩
  left_inv C := by
    apply Subtype.ext
    ext S
    change (Even (toggle S (tail S).out).ncard ↔ (tail S).out ∈ C.val) ↔ S ∈ C.val
    have l := C.property.edit (tail S).out (base_diff S)
    rw [return_diff] at l
    exact l.symm
  right_inv u := by
    ext t
    change (Even (toggle t.out (tail t.out).out).ncard ↔ tail t.out ∈ u) ↔ t ∈ u
    rw [show tail t.out = t from Quotient.out_eq t,toggle_same,Set.ncard_empty]
    have e : Even (0 : ℕ) := ⟨0,rfl⟩
    tauto

theorem Completes.same_tail (h : Completes C) (f : (toggle S T).Finite) :
    S ∈ C ↔ (Even (toggle S T).ncard ↔ T ∈ C) := by
  have g := h.edit T f
  rwa [return_diff] at g

open Cardinal

theorem tails_size (I : Type*) [Infinite I] : #(Tail I) = 2 ^ #I := by
  obtain ⟨e⟩ := spread_exists I
  have h : Function.Injective (fun S => tail (spread e S)) := by
    intro S T r
    have f := tail_eq.mp r
    by_contra n
    have a := Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_coe_iff.mpr f)
    rw [(spread_separates e n).1] at a
    exact (Cardinal.aleph0_le_mk I).not_gt a
  rw [← Cardinal.mk_set]
  exact le_antisymm Cardinal.mk_quotient_le (Cardinal.mk_le_of_injective h)

theorem completion_count (I : Type*) [Infinite I] :
    #{C : Set (Set I) // Completes C} = 2 ^ ((2 : Cardinal) ^ #I) := by
  rw [Cardinal.mk_congr (choices I),Cardinal.mk_set,tails_size]

theorem no_invariant [Infinite I] (h : Completes C) : ¬Invariant C := by
  obtain ⟨e⟩ := spread_exists I
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let S := toggle (spread e ∅) (spread e {i})
  have r : (∅ : Set I) ≠ {i} := fun t => (Set.singleton_nonempty _).ne_empty t.symm
  obtain ⟨a,b⟩ : #S = #I ∧ #↥Sᶜ = #I := spread_separates e r
  have d : ℵ₀ ≤ #S := a.symm ▸ Cardinal.aleph0_le_mk I
  have j : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun t =>
    d.not_gt (Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_coe_iff.mpr
      (show S.Finite by rw [t]; exact Set.finite_empty)))
  obtain ⟨x,l⟩ := j
  obtain ⟨P,Q,p,c,q,g,v⟩ := two_images d (a.trans b.symm).le (Set.singleton_subset_iff.mpr l)
  intro w
  have f := w.sizes (p.trans q.symm) (c.trans g.symm)
  have m := completion_iff.mp h x Q
  rw [← v,return_diff] at m
  tauto

#print axioms complete_side
#print axioms choices
#print axioms Completes.same_tail
#print axioms tails_size
#print axioms completion_count
#print axioms no_invariant

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
