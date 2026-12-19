import GaloisForLFunctions.HTGeometry.Distinctions.SmallestRegion

/-!
# Indivisibility and the size of a region

Forgetting a region is minimal exactly when every strictly
smaller region has nothing to forget. If there were an extra
retained distinction it would separate an atom, which cannot
itself be uncertain.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

def Small (r : B) := forget r ≠ ⊥ ∧ ∀ x < r, forget x = ⊥

theorem minimal_small (a : IsAtom (forget r)) : Small r := by
  refine ⟨a.1,fun x h => a.2 _ (lt_of_le_of_ne (forget_mono h.le) ?_)⟩
  exact fun e => h.not_ge ((forget_order a.1).mp e.ge)

theorem Small.equal (h : Small r) (l : x ≤ r) (k : forget x ≠ ⊥) : x = r :=
  (eq_or_lt_of_le l).resolve_right fun a => k (h.2 _ a)

theorem Small.atom (h : Small r) (l : x < r) (n : x ≠ ⊥) : IsAtom x :=
  (forget_trivial.mp (h.2 _ l)).resolve_left n

theorem Small.full (h : Small r) (l : u ≤ forget r) (k : ¬u.Keeps x) :
    u.doubt x = r :=
  h.equal (under_forget.mp l x) (uncertain_moves k)

theorem Small.undivided (h : Small r) (l : u ≤ forget r) (k : ¬u.Keeps x)
    (a : u.Keeps y) : (forget r).Keeps y := by
  have e := h.full l k
  have b : u.Keeps r := e ▸ u.keeps_doubt x
  apply forget_keeps.mpr
  by_cases q : r ≤ y
  · exact .inl q
  right
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra n
  have t := h.atom (show r ⊓ y < r from
    lt_of_le_of_ne inf_le_left (fun f => q (f.ge.trans inf_le_right))) n
  have m := (atom_exact t (b.meet a)).disjoint x
  rw [e] at m
  exact n (le_bot_iff.mp ((le_inf le_rfl inf_le_left).trans m.eq_bot.le))

theorem Small.minimal (h : Small r) : IsAtom (forget r) := by
  refine ⟨h.1,fun u k => ?_⟩
  by_contra n
  obtain ⟨x,t⟩ := changes n
  exact k.not_ge (weaker.mpr (fun _ a => h.undivided k.le t a))

theorem small_iff : IsAtom (forget r) ↔ Small r :=
  ⟨minimal_small,Small.minimal⟩

theorem Small.halves (h : Small r) (k : ¬(forget r).Keeps x) :
    IsAtom (r ⊓ x) ∧ IsAtom (r ⊓ xᶜ) := by
  rw [forget_keeps] at k
  constructor
  · exact h.atom (lt_of_le_of_ne inf_le_left
      (fun e => k (.inl (e.ge.trans inf_le_right))))
      (fun n => k (.inr (disjoint_iff.mpr n).le_compl_right))
  exact h.atom (lt_of_le_of_ne inf_le_left
    (fun e => k (.inr (e.ge.trans inf_le_right))))
    (fun n => k (.inl (without.mpr n)))

theorem Small.two (h : Small r) :
    ∃ a b : B, IsAtom a ∧ IsAtom b ∧ a ≠ b ∧ r = a ⊔ b := by
  obtain ⟨x,n⟩ := changes h.1
  obtain ⟨a,b⟩ := h.halves n
  refine ⟨_,_,a,b,fun e => a.1 ?_,(split_at r x).symm⟩
  exact le_bot_iff.mp ((le_inf inf_le_right (e.le.trans inf_le_right)).trans inf_compl_eq_bot.le)

end Loss

#print axioms Loss.minimal_small
#print axioms Loss.Small.full
#print axioms Loss.Small.undivided
#print axioms Loss.Small.minimal
#print axioms Loss.small_iff
#print axioms Loss.Small.halves
#print axioms Loss.Small.two

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
