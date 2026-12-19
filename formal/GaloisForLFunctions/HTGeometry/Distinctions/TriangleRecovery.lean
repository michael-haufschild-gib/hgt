import GaloisForLFunctions.HTGeometry.Distinctions.RecoveryOnSteps

/-!
# Minimal three-member recovery

Three steps around a triangle recover together. Removing
any one of them leaves its opposite point unprotected.
The three steps cannot all blur the same statement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

theorem from_ends (n : p ≠ q) (a : p ∈ endpoints u) (b : q ∈ endpoints u) :
    u = merge n :=
  determined ((two_in (a := positions B u) n a b).trans (merge_ends n).symm)

def triangle (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) : Set (Step B) :=
  {merge a,merge b,merge c}

theorem corner (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    p ∉ endpoints (merge c) := by
  rw [merge_ends]
  exact fun t => t.elim a b

theorem triangle_ok (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    Adequate (triangle a b c) := by
  apply (by_atoms ⟨p⟩).mpr
  intro z
  by_cases t : z ∈ endpoints (merge a)
  · rw [merge_ends] at t
    rcases t with rfl|rfl
    · exact ⟨merge c,.inr (.inr rfl),corner a b c⟩
    exact ⟨merge b,.inr (.inl rfl),corner a.symm c b⟩
  exact ⟨merge a,.inl rfl,t⟩

theorem triangle_basis (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    Basis (triangle a b c) := by
  refine ⟨triangle_ok a b c,?_⟩
  intro T h k z m
  rcases m with rfl|rfl|rfl
  · obtain ⟨u,t,f⟩ := k.covers r
    rcases h t with e|e|e
    · exact e ▸ t
    · rw [e,merge_ends] at f; exact (f (.inr rfl)).elim
    rw [e,merge_ends] at f; exact (f (.inr rfl)).elim
  · obtain ⟨u,t,f⟩ := k.covers q
    rcases h t with e|e|e
    · rw [e,merge_ends] at f; exact (f (.inr rfl)).elim
    · exact e ▸ t
    rw [e,merge_ends] at f; exact (f (.inl rfl)).elim
  obtain ⟨u,t,f⟩ := k.covers p
  rcases h t with e|e|e
  · rw [e,merge_ends] at f; exact (f (.inl rfl)).elim
  · rw [e,merge_ends] at f; exact (f (.inl rfl)).elim
  exact e ▸ t

theorem triangle_size (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    (triangle a b c).ncard = 3 := by
  have t : merge a ≠ merge b := by
    intro e
    have h := corner a.symm c b
    rw [← e,merge_ends] at h
    exact h (.inr rfl)
  have f := corner a b c
  exact Set.ncard_eq_three.mpr ⟨_,_,_,t,
    fun e => f (by rw [← e,merge_ends]; exact .inl rfl),
    fun e => f (by rw [← e,merge_ends]; exact .inl rfl),rfl⟩

theorem no_common_question (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) (x : B) :
    ¬∀ u ∈ triangle a b c, ¬u.val.Keeps x := by
  intro h
  have i := h (merge a) (.inl rfl)
  have j := h (merge b) (.inr (.inl rfl))
  have k := h (merge c) (.inr (.inr rfl))
  apply k
  apply (pair_keeps q.property r.property).mpr
  by_cases t : p.val ≤ x
  · exact iff_of_false
      (fun m => i ((pair_keeps p.property q.property).mpr (iff_of_true t m)))
      (fun m => j ((pair_keeps p.property r.property).mpr (iff_of_true t m)))
  exact iff_of_true
    (by_contra fun m => i ((pair_keeps p.property q.property).mpr (iff_of_false t m)))
    (by_contra fun m => j ((pair_keeps p.property r.property).mpr (iff_of_false t m)))

#print axioms from_ends
#print axioms triangle_ok
#print axioms triangle_basis
#print axioms triangle_size
#print axioms no_common_question

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
