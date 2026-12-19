import GaloisForLFunctions.HTGeometry.Distinctions.LocalLanguage

/-!
# An uncertainty can always be split

A statement is lost only if its uncertainty region crosses
both answers. Such a region has a nontrivial forgetting
operation of its own. For a minimal loss it is the whole loss.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

theorem atom_test (a : IsAtom r) (x : B) : r ≤ x ∨ r ≤ xᶜ := by
  rcases a.le_iff.mp (show r ⊓ x ≤ r from inf_le_left) with h|h
  · exact .inr (disjoint_iff.mpr h).le_compl_right
  exact .inl (h.ge.trans inf_le_right)

theorem moves : forget r ≠ ⊥ ↔ r ≠ ⊥ ∧ ¬ IsAtom r := by
  constructor
  · intro h
    exact ⟨fun e => h (exact_iff.mpr fun _ => forget_keeps.mpr (.inl (e.le.trans bot_le))),
      fun a => h (exact_iff.mpr fun x => forget_keeps.mpr (atom_test a x))⟩
  rintro ⟨n,h⟩ k
  apply h
  refine ⟨n,fun x t => ?_⟩
  have e := (forget_keeps.mp (exact_iff.mp k x)).resolve_left t.not_ge
  exact le_bot_iff.mp ((le_inf t.le le_rfl).trans (le_compl_iff_disjoint_right.mp e).eq_bot.le)

theorem forget_trivial : forget r = ⊥ ↔ r = ⊥ ∨ IsAtom r := by
  exact not_iff_not.mp (moves.trans not_or.symm)

theorem atom_exact (a : IsAtom r) (k : u.Keeps r) : u.ExactOn r := by
  intro x l
  rcases a.le_iff.mp l with rfl|rfl
  · exact u.keeps_bot
  exact k

theorem uncertain_cross (n : ¬u.Keeps x) : ¬ (forget (u.doubt x)).Keeps x := by
  intro h
  apply n
  rcases forget_keeps.mp h with a|a
  · exact fixed.mpr (by rw [range]; exact sup_le le_rfl a)
  exact untouched (le_compl_iff_disjoint_left.mp a)

theorem uncertain_moves (n : ¬u.Keeps x) : forget (u.doubt x) ≠ ⊥ :=
  fun h => uncertain_cross n (exact_iff.mp h x)

theorem atom_region (h : IsAtom u) (n : ¬u.Keeps x) : forget (u.doubt x) = u :=
  (h.le_iff_eq (uncertain_moves n)).mp (indivisible h x)

theorem changes (h : u ≠ ⊥) : ∃ x, ¬u.Keeps x := not_forall.mp (mt exact_iff.mpr h)

theorem unique_region (h : IsAtom u) : ∃! r, forget r = u := by
  obtain ⟨x,n⟩ := changes h.1
  have e := atom_region h n
  refine ⟨_,e,fun r a => le_antisymm ?_ ?_⟩
  · exact (forget_order (a.symm ▸ h.1)).mp (a.trans e.symm).le
  exact (forget_order (uncertain_moves n)).mp (e.trans a.symm).le

end Loss

#print axioms Loss.atom_test
#print axioms Loss.moves
#print axioms Loss.forget_trivial
#print axioms Loss.atom_exact
#print axioms Loss.uncertain_cross
#print axioms Loss.uncertain_moves
#print axioms Loss.atom_region
#print axioms Loss.unique_region

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
