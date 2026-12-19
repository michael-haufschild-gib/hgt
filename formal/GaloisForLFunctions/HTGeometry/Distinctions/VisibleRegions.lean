import GaloisForLFunctions.HTGeometry.Distinctions.TwoSidedRegions

/-!
# Splitting a coatom into two visible regions

A strict comparison between visible regions guarantees
enough room on the complement of every atom. The proof
works in incomplete Boolean algebras as well.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

theorem side_wide (t : s < r) (k : Wide s) (x : B) :
    Wide (r ⊓ x) ∨ Wide (r ⊓ xᶜ) := by
  by_contra h
  have l : ¬Wide (r ⊓ x) := fun n => h (.inl n)
  have m : ¬Wide (r ⊓ xᶜ) := fun n => h (.inr n)
  have e := split_at r x
  have y := k.up t.le
  have a : IsAtom (r ⊓ x) := by
    by_cases b : r ⊓ x = ⊥
    · rw [b,bot_sup_eq] at e
      exact (m (e.symm ▸ y)).elim
    exact not_not.mp fun z => l ⟨b,z⟩
  have b : IsAtom (r ⊓ xᶜ) := by
    by_cases g : r ⊓ xᶜ = ⊥
    · rw [g,sup_bot_eq] at e
      exact (l (e.symm ▸ y)).elim
    exact not_not.mp fun z => m ⟨g,z⟩
  rcases parts a b (t.le.trans e.ge) with z|z|z|z
  · exact k.1 z
  · exact k.not_below a z.le
  · exact k.not_below b z.le
  exact t.ne (z.trans e)

theorem remove_atom (t : s < r) (k : Wide s) (a : IsAtom x) : Wide (r ⊓ xᶜ) :=
  (side_wide t k x).resolve_left (fun b => b.not_below a inf_le_right)

theorem Rich.off_atom (h : Rich B) (a : IsAtom x) :
    ∃ p : B, Wide p ∧ p ≤ xᶜ ∧ Wide (xᶜ ⊓ pᶜ) := by
  obtain ⟨p,q,l⟩ := h
  rcases atom_test a q.val with k|k
  · refine ⟨q.valᶜ,q.property.2,compl_le_compl k,?_⟩
    rw [compl_compl,inf_comm]
    exact remove_atom l p.property.1 a
  refine ⟨p.val,p.property.1,le_compl_iff_le_compl.mpr (k.trans (compl_le_compl l.le)),?_⟩
  rw [inf_comm]
  exact remove_atom (compl_lt_compl_iff_lt.mpr l) q.property.2 a

theorem Rich.pieces (h : Rich B) (a : IsAtom x) :
    ∃ p q : Core B, Disjoint p.val q.val ∧ xᶜ = p.val ⊔ q.val := by
  obtain ⟨p,b,t,c⟩ := h.off_atom a
  refine ⟨⟨p,b,c.up inf_le_right⟩,⟨_,c,b.up (le_compl_iff_le_compl.mpr inf_le_right)⟩,
    Disjoint.mono le_rfl inf_le_right disjoint_compl_right,?_⟩
  change xᶜ = p ⊔ xᶜ ⊓ pᶜ
  have m := split_at xᶜ p
  rwa [inf_eq_right.mpr t,eq_comm] at m

theorem Rich.dense (h : Rich B) (k : Wide r) :
    r ≤ y ↔ ∀ p : Core B, p.val ≤ r → p.val ≤ y := by
  refine ⟨fun t _ l => l.trans t,fun t => ?_⟩
  by_cases n : r = ⊤
  · obtain ⟨p,_,_⟩ := h
    have a := sup_le (t p (le_top.trans n.ge)) (t (flip p) (le_top.trans n.ge))
    change p.val ⊔ p.valᶜ ≤ y at a
    rwa [sup_compl_eq_top,← n] at a
  by_cases b : IsAtom rᶜ
  · obtain ⟨p,q,_,e⟩ := h.pieces b
    rw [compl_compl] at e
    exact e.le.trans (sup_le (t p (le_sup_left.trans e.ge)) (t q (le_sup_right.trans e.ge)))
  exact t ⟨r,k,mt compl_eq_bot.mp n,b⟩ le_rfl

#print axioms side_wide
#print axioms remove_atom
#print axioms Rich.off_atom
#print axioms Rich.pieces
#print axioms Rich.dense

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
